"""Sammelt Verspätungen aller DB-Züge (DB Fernverkehr, DB Regio, S-Bahn) und schreibt stats.json.

Quelle: DB API Marketplace, Baustein "OpenBoards" (kostenlos, 10 Anfragen/Sekunde).
Aufruf: python3 collect.py <datenordner>
Umgebungsvariablen: DB_CLIENT_ID, DB_API_KEY

Zählweise: Jeder Zug (eine Fahrt) zählt einmal, und zwar mit seiner höchsten
tatsächlich eingetretenen Ankunftsverspätung an einem der abgefragten Bahnhöfe.
Steigt die Verspätung später weiter, wird nur der Zuwachs addiert.
Abgefragt werden alle ~5.400 Bahnhöfe: die großen bei jedem Lauf, der Rest reihum.
"""
import gzip
import json
import os
import re
import sys
import threading
import time
import urllib.error
import urllib.request
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta
from zoneinfo import ZoneInfo

HERE = os.path.dirname(os.path.abspath(__file__))
TZ = ZoneInfo("Europe/Berlin")
URL = "https://apis.deutschebahn.com/db-api-marketplace/apis/open-boards/v1/arrivals"
RATE = 8.0                 # Anfragen pro Sekunde (erlaubt: 10)
WORKERS = 6
MAX_RUNTIME = 8 * 60       # Sekunden pro Lauf
HUBS = 150                 # so viele große Bahnhöfe bei jedem Lauf
CHUNK = 1400               # so viele weitere Bahnhöfe pro Lauf (reihum)
WINDOW_BACK = 120          # Minuten zurück
WINDOW_AHEAD = 5
TOP_WINDOW = 60            # "Größte Verspätung jetzt": letzte 60 Minuten
RECENT_WINDOW = 60         # Pünktlichkeit "aktuell": Ankünfte der letzten 60 Minuten
LATE_FROM = 6              # ab 6 Minuten gilt ein Zug als verspätet (wie bei der DB)
DB_NAME = re.compile(r"(^|\W)DB(\W|$)|S-Bahn (Berlin|Hamburg)", re.I)


# ---------------------------------------------------------------- Hilfen
def parse_iso(s):
    return datetime.fromisoformat(s.replace("Z", "+00:00")).astimezone(TZ)


def iso(dt):
    return dt.isoformat(timespec="seconds")


def is_db(adm):
    if not adm:
        return False
    code, name = adm.get("operatorCode", "") or "", adm.get("operatorName", "") or ""
    return code.upper().startswith("DB") or (code.isdigit() and code.startswith("80")) or bool(DB_NAME.search(name))


def period_keys(now):
    y, w, _ = now.isocalendar()
    return {"day": now.strftime("%Y-%m-%d"), "week": f"{y}-W{w:02d}",
            "month": now.strftime("%Y-%m"), "year": now.strftime("%Y"), "total": "all"}


def empty_bucket():
    return {"minutes": 0, "trains": 0, "cancelled": 0}


def train_label(tr):
    cat = (tr.get("category") or "").strip()
    line = ((tr.get("line") or {}).get("name") or "").strip()
    if line:
        return line if line[:1].isalpha() else f"{cat} {line}".strip()
    return f"{cat} {tr.get('journeyNumber', '')}".strip()


# ---------------------------------------------------------------- API
class Api:
    def __init__(self, client_id, api_key):
        self.headers = {"DB-Client-Id": client_id, "DB-Api-Key": api_key,
                        "Content-Type": "application/json",
                        "Accept": "application/vnd.de.db.ris+json, application/json"}
        self.lock = threading.Lock()
        self.next_slot = 0.0
        self.calls = 0
        self.errors = {}

    def _wait(self):
        with self.lock:
            now = time.time()
            slot = max(now, self.next_slot)
            self.next_slot = slot + 1.0 / RATE
            self.calls += 1
        if slot > now:
            time.sleep(slot - now)

    def arrivals(self, eva, start, end):
        body = json.dumps({
            "stopPlaceOrStation": {"evaNumbers": [eva], "boardConfigurations": ["NONE"]},
            "timeWindow": {"timeStart": iso(start), "timeEnd": iso(end)},
            "maxEntriesPerTransportType": 50, "maxViaStops": 0, "languages": ["deu"],
            "sortBy": "TIME_SCHEDULE",
        }).encode()
        for attempt in range(3):
            self._wait()
            req = urllib.request.Request(URL, data=body, headers=self.headers, method="POST")
            try:
                with urllib.request.urlopen(req, timeout=30) as r:
                    return json.loads(r.read())
            except urllib.error.HTTPError as e:
                with self.lock:
                    self.errors[e.code] = self.errors.get(e.code, 0) + 1
                if e.code == 429 and attempt < 2:
                    time.sleep(3 + attempt * 5)
                    continue
                if e.code in (401, 403):
                    raise SystemExit(f"Zugang abgelehnt ({e.code}): Client ID / API Key prüfen und OpenBoards abonnieren.")
                return None
            except Exception:
                with self.lock:
                    self.errors["net"] = self.errors.get("net", 0) + 1
                if attempt < 2:
                    time.sleep(2)
                    continue
                return None
        return None


def fetch_station(api, eva, start, end, depth=0):
    """Holt die Ankunftstafel; wird sie abgeschnitten, wird das Zeitfenster geteilt."""
    data = api.arrivals(eva, start, end)
    if not data:
        return []
    truncated = (data.get("meta") or {}).get("truncatedTransportTypes") or []
    if truncated and depth < 3 and (end - start) > timedelta(minutes=10):
        mid = start + (end - start) / 2
        return fetch_station(api, eva, start, mid, depth + 1) + fetch_station(api, eva, mid, end, depth + 1)
    return [data]


# ---------------------------------------------------------------- Auswerten
def apply_board(state, board, now, top, recent=None):
    admins = {a.get("administrationId"): a for a in board.get("administrations") or []}
    names = {}
    for sp in board.get("stopPlaces") or []:
        ln = sp.get("localizedNames") or []
        if ln:
            names[sp.get("evaNumber")] = ln[0].get("name", "")
    keys = period_keys(now)
    trips = state["trips"]
    add_min = add_trains = add_cancel = 0
    for a in board.get("arrivals") or []:
        tr = a.get("transport") or {}
        if not is_db(admins.get(tr.get("administrationId"))):
            continue
        jid = a.get("journeyId")
        if not jid or not a.get("timeSchedule"):
            continue
        ts = parse_iso(a["timeSchedule"])
        rec = trips.get(jid) or {"m": 0, "c": 0, "d": ts.strftime("%Y-%m-%d")}
        changed = False
        if a.get("cancelled") or (a.get("journeyInfo") or {}).get("journeyCancelled"):
            if not rec["c"] and ts <= now + timedelta(hours=1):
                rec["c"] = 1
                add_cancel += 1
                changed = True
        elif a.get("timeType") == "REAL" and a.get("time"):
            t = parse_iso(a["time"])
            if t <= now:
                delay = int((t - ts).total_seconds() // 60)
                if recent is not None and t >= now - timedelta(minutes=RECENT_WINDOW):
                    recent[jid] = max(recent.get(jid, -999), delay)
                if delay > rec["m"]:
                    if rec["m"] == 0:
                        add_trains += 1
                    add_min += delay - rec["m"]
                    rec["m"] = delay
                    changed = True
                if t >= now - timedelta(minutes=TOP_WINDOW) and delay > top.get("delay", 0):
                    ji = a.get("journeyInfo") or {}
                    o = (ji.get("origin") or {}).get("evaNumber")
                    d = (ji.get("destination") or {}).get("evaNumber")
                    direction = ((tr.get("direction") or {}).get("texts") or [""])[0]
                    top.update({"train": train_label(tr), "from": names.get(o, ""),
                                "to": names.get(d, "") or direction,
                                "station": names.get(a.get("evaNumber"), ""),
                                "delay": delay, "at": iso(t)})
        if changed:
            trips[jid] = rec
    if add_min or add_trains or add_cancel:
        for period, key in keys.items():
            b = state["counters"].setdefault(period, {}).setdefault(key, empty_bucket())
            b["minutes"] += add_min
            b["trains"] += add_trains
            b["cancelled"] += add_cancel
    return add_min, add_trains, add_cancel


# ---------------------------------------------------------------- Zustand
def load_state(path, now):
    if os.path.exists(path):
        try:
            with gzip.open(path, "rt", encoding="utf-8") as f:
                st = json.load(f)
            if st.get("v") == 2:
                return st
            print("Alter Datenstand (andere Schnittstelle), Zähler bleiben erhalten.")
            return {"v": 2, "started": st.get("started", iso(now)), "counters": st.get("counters", {}),
                    "trips": {}, "cursor": 0, "history": st.get("history", [])}
        except Exception as e:
            print("Zustand unlesbar, starte neu:", e)
    return {"v": 2, "started": iso(now), "counters": {}, "trips": {}, "cursor": 0, "history": []}


def prune(state, now):
    oldest = (now - timedelta(days=2)).strftime("%Y-%m-%d")
    state["trips"] = {k: v for k, v in state["trips"].items() if v["d"] >= oldest}
    for period, keep in (("day", 120), ("week", 60)):
        b = state["counters"].get(period, {})
        for k in sorted(b)[:-keep]:
            del b[k]
    state["history"] = state.get("history", [])[-200:]


def build_stats(state, now, top, current=None):
    periods = {}
    for period, key in period_keys(now).items():
        periods[period] = {"key": key, **state["counters"].get(period, {}).get(key, empty_bucket())}
    days = state["counters"].get("day", {})
    return {
        "updated": iso(now),
        "started": state["started"],
        "stations": state.get("stationsTotal", 0),
        "periods": periods,
        "lastDays": [{"key": k, **days[k]} for k in sorted(days)[-14:]],
        "history": state.get("history", [])[-36:],
        "top": top or None,
        "current": current,
        "method": "Höchste gemessene Ankunftsverspätung je Zug, nur DB-Züge",
        "source": "DB API Marketplace – OpenBoards (DB InfraGO)",
    }


def load_stations():
    """Bahnhofsliste: stations.json, sonst full.ndjson aus dem offenen Datensatz db-stations."""
    js = os.path.join(HERE, "stations.json")
    if os.path.exists(js):
        with open(js, encoding="utf-8") as f:
            return json.load(f)
    out = []
    with open(os.path.join(HERE, "full.ndjson"), encoding="utf-8") as f:
        for line in f:
            s = json.loads(line)
            if s.get("id") and s.get("name"):
                out.append([s["id"], s["name"], s.get("weight") or 0])
    out.sort(key=lambda x: -x[2])
    return out


# ---------------------------------------------------------------- Hauptlauf
def main():
    datadir = sys.argv[1] if len(sys.argv) > 1 else "data"
    os.makedirs(datadir, exist_ok=True)
    cid, key = os.environ.get("DB_CLIENT_ID"), os.environ.get("DB_API_KEY")
    if not cid or not key:
        sys.exit("DB_CLIENT_ID und DB_API_KEY fehlen (GitHub Secrets).")

    t0 = time.time()
    now = datetime.now(TZ)
    state_path = os.path.join(datadir, "state.json.gz")
    state = load_state(state_path, now)
    stations = load_stations()                        # [eva, name, gewicht], nach Größe sortiert
    state["stationsTotal"] = len(stations)

    hubs, rest = stations[:HUBS], stations[HUBS:]
    cur = state.get("cursor", 0) % max(1, len(rest))
    chunk = (rest[cur:] + rest[:cur])[:CHUNK]
    todo = hubs + chunk

    api = Api(cid, key)
    start, end = now - timedelta(minutes=WINDOW_BACK), now + timedelta(minutes=WINDOW_AHEAD)
    top = {}
    recent = {}
    tot = [0, 0, 0]
    done = 0
    stop = threading.Event()

    def job(st):
        if stop.is_set():
            return None
        return fetch_station(api, st[0], start, end)

    with ThreadPoolExecutor(WORKERS) as ex:
        futs = {ex.submit(job, st): st for st in todo}
        for fut in as_completed(futs):
            if time.time() - t0 > MAX_RUNTIME:
                stop.set()
            boards = fut.result()
            if boards is None:
                continue
            done += 1
            for b in boards:
                m, tr, c = apply_board(state, b, datetime.now(TZ), top, recent)
                tot[0] += m
                tot[1] += tr
                tot[2] += c

    done_rest = max(0, done - len(hubs))
    state["cursor"] = (cur + done_rest) % max(1, len(rest))
    now = datetime.now(TZ)
    state["history"].append({"t": now.isoformat(timespec="minutes"), "m": tot[0]})
    prune(state, now)
    late = sum(1 for d in recent.values() if d >= LATE_FROM)
    current = {"windowMin": RECENT_WINDOW, "lateFrom": LATE_FROM, "trains": len(recent), "late": late,
               "pct": round(100 * late / len(recent), 1) if recent else None}
    stats = build_stats(state, now, top, current)

    with gzip.open(state_path, "wt", encoding="utf-8") as f:
        json.dump(state, f, separators=(",", ":"), ensure_ascii=False)
    with open(os.path.join(datadir, "stats.json"), "w", encoding="utf-8") as f:
        json.dump(stats, f, ensure_ascii=False, indent=1)
    print(f"Fertig: {done} Bahnhöfe, {api.calls} Abfragen, Fehler {api.errors}, +{tot[0]} Min., "
          f"+{tot[1]} verspätete Züge, +{tot[2]} Ausfälle, {time.time() - t0:.0f}s")


if __name__ == "__main__":
    main()
