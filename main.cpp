#include <SFML/Graphics.hpp>
#include <SFML/System.hpp>
#include <algorithm>
#include <atomic>
#include <cctype>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <filesystem>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <memory>
#include <queue>
#include <set>
#include <sstream>
#include <string>
#include <sys/stat.h>
#include <vector>

namespace fs = std::filesystem;
using std::string;
using std::vector;

struct Huffman { int count[16]; int symbol[320]; };

struct Bits {
    std::streambuf* in;
    uint32_t buffer = 0;
    int used = 0;
    bool bad = false;
    int byte() {
        int c = in->sbumpc();
        if (c == EOF) { bad = true; return 0; }
        return c;
    }
    int get(int n) {
        while (used < n) { buffer |= (uint32_t)byte() << used; used += 8; if (bad) return 0; }
        int v = buffer & ((1u << n) - 1);
        buffer >>= n;
        used -= n;
        return v;
    }
};

void buildHuffman(Huffman& h, const int* lengths, int n) {
    int offset[16] = {0};
    for (int& c : h.count) c = 0;
    for (int i = 0; i < n; i++) h.count[lengths[i]]++;
    h.count[0] = 0;
    for (int i = 1; i < 16; i++) offset[i] = offset[i - 1] + h.count[i - 1];
    for (int i = 0; i < n; i++) if (lengths[i]) h.symbol[offset[lengths[i]]++] = i;
}

int decode(Bits& b, const Huffman& h) {
    int code = 0, first = 0, index = 0;
    for (int len = 1; len < 16; len++) {
        code |= b.get(1);
        int count = h.count[len];
        if (code - first < count) return h.symbol[index + code - first];
        index += count;
        first = (first + count) << 1;
        code <<= 1;
    }
    b.bad = true;
    return 256;
}

bool inflateStream(std::istream& in, string& out, size_t limit = 32u << 20) {
    static const int lenBase[29] = {3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258};
    static const int lenExtra[29] = {0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0};
    static const int distBase[30] = {1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577};
    static const int distExtra[30] = {0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13};
    static const int order[19] = {16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15};
    Bits b{in.rdbuf()};
    out.clear();
    b.byte();
    b.byte();
    int last = 0;
    while (!last && !b.bad) {
        last = b.get(1);
        int type = b.get(2);
        if (type == 0) {
            b.buffer = 0;
            b.used = 0;
            int len = b.byte();
            len |= b.byte() << 8;
            b.byte();
            b.byte();
            while (len-- > 0 && !b.bad) out += (char)b.byte();
            continue;
        }
        if (type == 3) return false;
        Huffman lit, dist;
        int lengths[320] = {0};
        if (type == 1) {
            for (int i = 0; i < 288; i++) lengths[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;
            buildHuffman(lit, lengths, 288);
            for (int i = 0; i < 30; i++) lengths[i] = 5;
            buildHuffman(dist, lengths, 30);
        } else {
            int nlit = b.get(5) + 257, ndist = b.get(5) + 1, ncode = b.get(4) + 4;
            int codeLengths[19] = {0};
            for (int i = 0; i < ncode; i++) codeLengths[order[i]] = b.get(3);
            Huffman codes;
            buildHuffman(codes, codeLengths, 19);
            int i = 0;
            while (i < nlit + ndist && !b.bad) {
                int s = decode(b, codes), value = 0, repeat = 1;
                if (s < 16) value = s;
                else if (s == 16) { value = i ? lengths[i - 1] : 0; repeat = 3 + b.get(2); }
                else if (s == 17) repeat = 3 + b.get(3);
                else repeat = 11 + b.get(7);
                while (repeat-- > 0 && i < 320) lengths[i++] = value;
            }
            buildHuffman(lit, lengths, nlit);
            buildHuffman(dist, lengths + nlit, ndist);
        }
        while (!b.bad) {
            int s = decode(b, lit);
            if (s == 256) break;
            if (s < 256) { out += (char)s; }
            else {
                s -= 257;
                if (s >= 29) return false;
                int len = lenBase[s] + b.get(lenExtra[s]);
                int d = decode(b, dist);
                if (d >= 30) return false;
                size_t back = distBase[d] + b.get(distExtra[d]);
                if (back > out.size()) return false;
                while (len-- > 0) out += out[out.size() - back];
            }
            if (out.size() > limit) return false;
        }
    }
    return !b.bad;
}

uint32_t be32(const string& s, size_t p) {
    if (p + 4 > s.size()) return 0;
    return ((uint32_t)(unsigned char)s[p] << 24) | ((uint32_t)(unsigned char)s[p + 1] << 16) |
           ((uint32_t)(unsigned char)s[p + 2] << 8) | (uint32_t)(unsigned char)s[p + 3];
}

string toHex(const char* p) {
    static const char* digits = "0123456789abcdef";
    string r;
    for (int i = 0; i < 20; i++) { unsigned char c = p[i]; r += digits[c >> 4]; r += digits[c & 15]; }
    return r;
}

string readFile(const fs::path& p, size_t limit = 64u << 20) {
    std::ifstream in(p, std::ios::binary);
    if (!in) return "";
    string r;
    char buf[65536];
    while (r.size() < limit && (in.read(buf, sizeof buf) || in.gcount() > 0)) r.append(buf, (size_t)in.gcount());
    return r;
}

string trim(string s) {
    while (!s.empty() && std::isspace((unsigned char)s.back())) s.pop_back();
    size_t i = 0;
    while (i < s.size() && std::isspace((unsigned char)s[i])) i++;
    return s.substr(i);
}

bool startsWith(const string& s, const string& p) { return s.compare(0, p.size(), p) == 0; }

long long modifiedTime(const fs::path& p) {
    struct stat st;
    if (stat(p.string().c_str(), &st) != 0) return 0;
    return (long long)st.st_mtime;
}

struct Object { string type, data; };

struct Pack { string idx; fs::path path; std::unique_ptr<std::ifstream> file; };

enum Kind { COMMIT, ADD, PUSH, PULL, FETCH, MERGE, BRANCH, REWRITE, STASH, TAG, CLONE, KINDS };

const char* kindName[KINDS] = {"Commit", "Add", "Push", "Pull", "Fetch", "Merge", "Branch", "Rewrite", "Stash", "Tag", "Clone"};
const char* kindGlyph[KINDS] = {"C", "+", "Up", "Dn", "F", "M", "B", "R", "S", "T", "Cl"};

struct Event {
    Kind kind = COMMIT;
    long long time = 0;
    int order = 0;
    string label, title, ref, oldId, newId, who, path;
};

struct Commit {
    string id, tree, author, email, message;
    vector<string> parents;
    long long time = 0;
};

struct Change { char status; string path, oldId, newId; };

struct GraphRow {
    string id;
    int lane = 0;
    vector<std::pair<int, int>> lines;
};

struct GitFile { string path; uintmax_t size; };

struct Repo {
    fs::path work, git, common;
    string error, head, headId;
    vector<Pack> packs;
    std::map<string, Object> cache;
    std::map<string, string> refs;
    std::map<string, Commit> commits;
    vector<Event> events;
    vector<Change> staged;
    vector<string> conflicts, states, remotes;
    vector<GraphRow> graph;
    vector<GitFile> files;
    int lanes = 1;
};

bool findRepo(Repo& r, fs::path start) {
    std::error_code ec;
    fs::path p = fs::absolute(start, ec);
    if (p.filename().empty()) p = p.parent_path();
    while (!p.empty()) {
        fs::path g = p / ".git";
        if (p.filename() == ".git" && fs::exists(p / "HEAD", ec)) { g = p; p = p.parent_path(); }
        if (fs::is_directory(g, ec)) { r.work = p; r.git = g; break; }
        if (fs::is_regular_file(g, ec)) {
            string t = trim(readFile(g));
            if (startsWith(t, "gitdir: ")) {
                fs::path d = t.substr(8);
                r.work = p;
                r.git = d.is_absolute() ? d : p / d;
                break;
            }
        }
        if (p == p.parent_path()) return false;
        p = p.parent_path();
    }
    if (r.git.empty()) return false;
    r.common = r.git;
    string c = trim(readFile(r.git / "commondir"));
    if (!c.empty()) r.common = fs::path(c).is_absolute() ? fs::path(c) : r.git / c;
    return true;
}

void openPacks(Repo& r) {
    std::error_code ec;
    for (fs::directory_iterator it(r.common / "objects" / "pack", ec), end; !ec && it != end; it.increment(ec)) {
        if (it->path().extension() != ".idx") continue;
        Pack p;
        p.idx = readFile(it->path(), 512u << 20);
        if (p.idx.size() < 1032 || be32(p.idx, 0) != 0xff744f63u) continue;
        p.path = it->path();
        p.path.replace_extension(".pack");
        r.packs.push_back(std::move(p));
    }
}

long long packOffset(const Pack& p, const string& id) {
    unsigned char raw[20];
    for (int i = 0; i < 20; i++) raw[i] = (unsigned char)std::strtol(id.substr(i * 2, 2).c_str(), nullptr, 16);
    uint32_t n = be32(p.idx, 8 + 255 * 4);
    uint32_t lo = raw[0] ? be32(p.idx, 8 + (raw[0] - 1) * 4) : 0;
    uint32_t hi = be32(p.idx, 8 + raw[0] * 4);
    size_t names = 1032, offsets = names + (size_t)n * 24, large = offsets + (size_t)n * 4;
    if (large > p.idx.size()) return -1;
    while (lo < hi) {
        uint32_t mid = lo + (hi - lo) / 2;
        int c = std::char_traits<char>::compare(p.idx.data() + names + (size_t)mid * 20, (const char*)raw, 20);
        if (c == 0) {
            uint32_t o = be32(p.idx, offsets + (size_t)mid * 4);
            if (!(o & 0x80000000u)) return o;
            size_t at = large + (size_t)(o & 0x7fffffffu) * 8;
            return ((long long)be32(p.idx, at) << 32) | be32(p.idx, at + 4);
        }
        if (c < 0) lo = mid + 1; else hi = mid;
    }
    return -1;
}

Object readObject(Repo& r, const string& id, int depth = 0);

string applyDelta(const string& base, const string& delta) {
    size_t p = 0;
    auto size = [&]() {
        size_t v = 0;
        int shift = 0;
        unsigned char c = 128;
        while ((c & 128) && p < delta.size()) { c = delta[p++]; v |= (size_t)(c & 127) << shift; shift += 7; }
        return v;
    };
    size();
    string out;
    out.reserve(size());
    while (p < delta.size()) {
        unsigned char op = delta[p++];
        if (op & 128) {
            size_t off = 0, len = 0;
            for (int i = 0; i < 4; i++) if (op & (1 << i) && p < delta.size()) off |= (size_t)(unsigned char)delta[p++] << (8 * i);
            for (int i = 0; i < 3; i++) if (op & (16 << i) && p < delta.size()) len |= (size_t)(unsigned char)delta[p++] << (8 * i);
            if (len == 0) len = 0x10000;
            if (off + len > base.size()) break;
            out.append(base, off, len);
        } else {
            if (p + op > delta.size()) break;
            out.append(delta, p, op);
            p += op;
        }
    }
    return out;
}

Object readPacked(Repo& r, Pack& p, long long offset, int depth) {
    Object o;
    if (depth > 100) return o;
    string key = p.path.string() + ":" + std::to_string(offset);
    auto hit = r.cache.find(key);
    if (hit != r.cache.end()) return hit->second;
    if (!p.file) p.file = std::make_unique<std::ifstream>(p.path, std::ios::binary);
    std::ifstream& in = *p.file;
    in.clear();
    in.seekg(offset);
    int c = in.get();
    int type = (c >> 4) & 7;
    while (c != EOF && (c & 128)) c = in.get();
    Object base;
    long long baseOffset = -1;
    string baseId;
    if (type == 6) {
        c = in.get();
        long long back = c & 127;
        while (c != EOF && (c & 128)) { c = in.get(); back = ((back + 1) << 7) | (c & 127); }
        baseOffset = offset - back;
    } else if (type == 7) {
        char raw[20] = {0};
        in.read(raw, 20);
        baseId = toHex(raw);
    }
    string data;
    if (!inflateStream(in, data)) return o;
    if (type >= 1 && type <= 4) {
        const char* names[] = {"", "commit", "tree", "blob", "tag"};
        o.type = names[type];
        o.data = std::move(data);
    } else if (type == 6 || type == 7) {
        base = type == 6 ? readPacked(r, p, baseOffset, depth + 1) : readObject(r, baseId, depth + 1);
        if (base.type.empty()) return o;
        o.type = base.type;
        o.data = applyDelta(base.data, data);
    }
    if (o.data.size() < 1u << 20) {
        if (r.cache.size() > 3000) r.cache.clear();
        r.cache[key] = o;
    }
    return o;
}

fs::path loosePath(const Repo& r, const string& id) {
    return r.common / "objects" / id.substr(0, 2) / id.substr(2);
}

Object parseLoose(const fs::path& path) {
    Object o;
    std::ifstream in(path, std::ios::binary);
    string data;
    if (!in || !inflateStream(in, data)) return o;
    size_t space = data.find(' '), zero = data.find('\0');
    if (space == string::npos || zero == string::npos) return o;
    o.type = data.substr(0, space);
    o.data = data.substr(zero + 1);
    return o;
}

Object readObject(Repo& r, const string& id, int depth) {
    if (id.size() != 40) return Object();
    Object o = parseLoose(loosePath(r, id));
    if (!o.type.empty()) return o;
    for (Pack& p : r.packs) {
        long long at = packOffset(p, id);
        if (at >= 0) return readPacked(r, p, at, depth);
    }
    return o;
}

void parseSignature(const string& line, string& name, string& email, long long& time) {
    size_t a = line.find('<'), b = line.find('>');
    if (a == string::npos || b == string::npos) return;
    name = trim(line.substr(0, a));
    email = line.substr(a + 1, b - a - 1);
    time = std::atoll(line.c_str() + b + 1);
}

bool loadCommit(Repo& r, const string& id, Commit& c) {
    Object o = readObject(r, id);
    if (o.type != "commit") return false;
    c.id = id;
    std::istringstream in(o.data);
    string line;
    while (std::getline(in, line) && !line.empty()) {
        if (startsWith(line, "tree ")) c.tree = line.substr(5);
        else if (startsWith(line, "parent ")) c.parents.push_back(line.substr(7));
        else if (startsWith(line, "author ")) { long long t; parseSignature(line.substr(7), c.author, c.email, t); }
        else if (startsWith(line, "committer ")) { string n, e; parseSignature(line.substr(10), n, e, c.time); }
    }
    std::ostringstream rest;
    rest << in.rdbuf();
    c.message = trim(rest.str());
    return true;
}

struct Entry { string mode, name, id; };

vector<Entry> readTree(Repo& r, const string& id) {
    vector<Entry> list;
    Object o = readObject(r, id);
    size_t p = 0;
    while (o.type == "tree" && p < o.data.size()) {
        size_t space = o.data.find(' ', p), zero = o.data.find('\0', p);
        if (space == string::npos || zero == string::npos || zero + 21 > o.data.size()) break;
        list.push_back({o.data.substr(p, space - p), o.data.substr(space + 1, zero - space - 1), toHex(o.data.data() + zero + 1)});
        p = zero + 21;
    }
    return list;
}

void diffTrees(Repo& r, const string& a, const string& b, const string& prefix, vector<Change>& out, size_t limit, int depth = 0) {
    if (a == b || out.size() >= limit || depth > 40) return;
    std::map<string, std::pair<Entry, Entry>> both;
    for (Entry& e : readTree(r, a)) both[e.name].first = e;
    for (Entry& e : readTree(r, b)) both[e.name].second = e;
    for (auto& item : both) {
        Entry& x = item.second.first;
        Entry& y = item.second.second;
        if (x.id == y.id && x.mode == y.mode) continue;
        bool xDir = x.mode == "40000", yDir = y.mode == "40000";
        string path = prefix + item.first;
        if (xDir || yDir) diffTrees(r, xDir ? x.id : "", yDir ? y.id : "", path + "/", out, limit, depth + 1);
        bool xFile = !x.id.empty() && !xDir, yFile = !y.id.empty() && !yDir;
        if ((xFile || yFile) && out.size() < limit)
            out.push_back({!xFile ? 'A' : !yFile ? 'D' : 'M', path, xFile ? x.id : "", yFile ? y.id : ""});
    }
}

struct IndexEntry { string path, id; int stage; long long mtime; };

vector<IndexEntry> readIndex(const fs::path& path) {
    vector<IndexEntry> list;
    string d = readFile(path, 512u << 20);
    if (d.size() < 12 || !startsWith(d, "DIRC")) return list;
    uint32_t version = be32(d, 4), count = be32(d, 8);
    size_t p = 12;
    string previous;
    for (uint32_t i = 0; i < count && p + 62 <= d.size(); i++) {
        size_t start = p;
        IndexEntry e;
        e.mtime = be32(d, p + 8);
        e.id = toHex(d.data() + p + 40);
        int flags = ((unsigned char)d[p + 60] << 8) | (unsigned char)d[p + 61];
        e.stage = (flags >> 12) & 3;
        p += 62;
        if (version >= 3 && (flags & 0x4000)) p += 2;
        size_t strip = 0;
        if (version == 4) {
            unsigned char c = d[p++];
            strip = c & 127;
            while ((c & 128) && p < d.size()) { c = d[p++]; strip = ((strip + 1) << 7) | (c & 127); }
        }
        size_t zero = d.find('\0', p);
        if (zero == string::npos) break;
        string name = d.substr(p, zero - p);
        if (version == 4) {
            e.path = previous.substr(0, previous.size() - std::min(strip, previous.size())) + name;
            p = zero + 1;
        } else {
            e.path = name;
            p = start + ((zero - start + 8) & ~(size_t)7);
        }
        previous = e.path;
        list.push_back(e);
    }
    return list;
}

void readRefs(Repo& r) {
    std::istringstream packed(readFile(r.common / "packed-refs"));
    string line;
    while (std::getline(packed, line)) {
        line = trim(line);
        if (line.size() > 41 && line[0] != '#' && line[0] != '^') r.refs[line.substr(41)] = line.substr(0, 40);
    }
    std::error_code ec;
    for (fs::recursive_directory_iterator it(r.common / "refs", ec), end; !ec && it != end; it.increment(ec)) {
        if (!it->is_regular_file(ec)) continue;
        string v = trim(readFile(it->path()));
        if (v.size() == 40) r.refs[it->path().lexically_relative(r.common).generic_string()] = v;
    }
}

string shortRef(const string& ref) {
    for (const char* p : {"refs/heads/", "refs/remotes/", "refs/tags/", "refs/"})
        if (startsWith(ref, p)) return ref.substr(string(p).size());
    return ref;
}

void classify(Event& e) {
    const string& m = e.title;
    auto set = [&](Kind k, const char* label) { e.kind = k; e.label = label; };
    if (startsWith(m, "commit (amend)")) set(COMMIT, "Amend");
    else if (startsWith(m, "commit (merge)")) set(MERGE, "Merge commit");
    else if (startsWith(m, "commit")) set(COMMIT, "Commit");
    else if (startsWith(m, "update by push")) set(PUSH, "Push");
    else if (startsWith(m, "pull")) set(PULL, "Pull");
    else if (startsWith(m, "fetch")) set(FETCH, "Fetch");
    else if (startsWith(m, "clone")) set(CLONE, "Clone");
    else if (startsWith(m, "merge")) set(MERGE, "Merge");
    else if (startsWith(m, "checkout")) set(BRANCH, "Switch");
    else if (startsWith(m, "branch") || startsWith(m, "Branch")) set(BRANCH, "Branch");
    else if (startsWith(m, "rebase")) set(REWRITE, "Rebase");
    else if (startsWith(m, "reset")) set(REWRITE, "Reset");
    else if (startsWith(m, "cherry-pick")) set(REWRITE, "Cherry-pick");
    else if (startsWith(m, "revert")) set(REWRITE, "Revert");
    else set(BRANCH, "Ref update");
}

void readReflog(Repo& r, const fs::path& file, const string& ref, std::set<string>& seen, int& order) {
    std::istringstream in(readFile(file));
    string line;
    while (std::getline(in, line)) {
        if (line.size() < 83) continue;
        size_t tab = line.find('\t');
        Event e;
        e.oldId = line.substr(0, 40);
        e.newId = line.substr(41, 40);
        string email;
        parseSignature(line.substr(82, tab == string::npos ? string::npos : tab - 82), e.who, email, e.time);
        e.title = tab == string::npos ? "" : trim(line.substr(tab + 1));
        e.ref = shortRef(ref);
        e.order = order++;
        classify(e);
        if (ref == "refs/stash") { e.kind = STASH; e.label = "Stash"; }
        string key = e.oldId + e.newId + std::to_string(e.time);
        bool local = startsWith(ref, "refs/heads/");
        if (local && e.kind != BRANCH && seen.count(key)) continue;
        if (ref == "HEAD" || local) seen.insert(key);
        r.events.push_back(e);
    }
}

void buildGraph(Repo& r) {
    std::map<string, int> waiting;
    for (auto& c : r.commits) for (auto& p : c.second.parents) if (r.commits.count(p)) waiting[p]++;
    std::priority_queue<std::pair<long long, string>> ready;
    for (auto& c : r.commits) if (!waiting.count(c.first)) ready.push({c.second.time, c.first});
    vector<string> lanes;
    while (!ready.empty()) {
        string id = ready.top().second;
        ready.pop();
        Commit& c = r.commits[id];
        GraphRow row;
        row.id = id;
        auto found = std::find(lanes.begin(), lanes.end(), id);
        if (found == lanes.end()) {
            found = std::find(lanes.begin(), lanes.end(), "");
            if (found == lanes.end()) found = lanes.insert(lanes.end(), "");
        }
        row.lane = (int)(found - lanes.begin());
        vector<string> next = lanes;
        next.resize(std::max(next.size(), (size_t)row.lane + 1));
        for (string& s : next) if (s == id) s.clear();
        vector<int> targets;
        for (size_t i = 0; i < c.parents.size(); i++) {
            const string& p = c.parents[i];
            if (!r.commits.count(p)) continue;
            auto at = std::find(next.begin(), next.end(), p);
            if (at == next.end()) {
                if (i == 0 && next[row.lane].empty()) at = next.begin() + row.lane;
                else {
                    at = std::find(next.begin(), next.end(), "");
                    if (at == next.end()) at = next.insert(next.end(), "");
                }
                *at = p;
            }
            targets.push_back((int)(at - next.begin()));
            if (--waiting[p] == 0) ready.push({r.commits[p].time, p});
        }
        for (size_t i = 0; i < lanes.size(); i++) {
            if (lanes[i].empty() || lanes[i] == id) continue;
            row.lines.push_back({(int)i, (int)i});
        }
        for (int t : targets) row.lines.push_back({-1, t});
        lanes = next;
        r.lanes = std::max(r.lanes, (int)lanes.size());
        r.graph.push_back(row);
    }
}

void loadRepo(Repo& r, const string& start) {
    if (!findRepo(r, start)) { r.error = "No .git folder found in this path or any parent folder."; return; }
    std::error_code ec;
    if (fs::exists(r.common / "reftable", ec)) { r.error = "This repository uses the reftable format, which is not supported."; return; }
    string config = readFile(r.common / "config");
    if (config.find("objectformat = sha256") != string::npos) { r.error = "SHA-256 repositories are not supported."; return; }
    std::istringstream cf(config);
    string line, section;
    while (std::getline(cf, line)) {
        line = trim(line);
        if (!line.empty() && line[0] == '[') section = line;
        else if (startsWith(section, "[remote ") && startsWith(line, "url")) {
            size_t q = section.find('"'), eq = line.find('=');
            if (q == string::npos || eq == string::npos) continue;
            string url = trim(line.substr(eq + 1));
            size_t at = url.find('@'), scheme = url.find("://");
            if (scheme != string::npos && at != string::npos) url.erase(scheme + 3, at - scheme - 2);
            r.remotes.push_back(section.substr(q + 1, section.rfind('"') - q - 1) + "  " + url);
        }
    }
    openPacks(r);
    readRefs(r);
    string head = trim(readFile(r.git / "HEAD"));
    if (startsWith(head, "ref: ")) {
        r.head = shortRef(head.substr(5));
        r.headId = r.refs[head.substr(5)];
    } else {
        r.head = "detached";
        r.headId = head;
    }

    int order = 0;
    std::set<string> seen;
    readReflog(r, r.git / "logs" / "HEAD", "HEAD", seen, order);
    vector<std::pair<fs::path, string>> logs;
    for (fs::recursive_directory_iterator it(r.common / "logs" / "refs", ec), end; !ec && it != end; it.increment(ec))
        if (it->is_regular_file(ec)) logs.push_back({it->path(), it->path().lexically_relative(r.common / "logs").generic_string()});
    std::sort(logs.begin(), logs.end());
    for (auto& l : logs) readReflog(r, l.first, l.second, seen, order);

    vector<string> todo;
    if (r.headId.size() == 40) todo.push_back(r.headId);
    for (auto& ref : r.refs) {
        string id = ref.second;
        Object o = readObject(r, id);
        Event tag;
        tag.kind = TAG;
        tag.label = "Tag";
        tag.ref = shortRef(ref.first);
        tag.title = "tag " + tag.ref;
        tag.time = modifiedTime(r.common / ref.first);
        if (o.type == "tag") {
            std::istringstream in(o.data);
            while (std::getline(in, line) && !line.empty()) {
                if (startsWith(line, "object ")) id = line.substr(7);
                if (startsWith(line, "tagger ")) { string email; parseSignature(line.substr(7), tag.who, email, tag.time); }
            }
        }
        if (startsWith(ref.first, "refs/tags/")) {
            tag.newId = id;
            tag.order = order++;
            r.events.push_back(tag);
        }
        todo.push_back(id);
    }
    for (const Event& e : r.events) if (e.newId.size() == 40) todo.push_back(e.newId);
    while (!todo.empty() && r.commits.size() < 20000) {
        string id = todo.back();
        todo.pop_back();
        if (r.commits.count(id)) continue;
        Commit c;
        if (!loadCommit(r, id, c)) continue;
        for (auto& p : c.parents) todo.push_back(p);
        r.commits[id] = c;
    }

    std::set<string> logged, stashInternal;
    for (Event& e : r.events) {
        if (e.kind == COMMIT || e.label == "Merge commit" || e.title.find("Merge made by") != string::npos) logged.insert(e.newId);
        if (e.kind == STASH) {
            auto c = r.commits.find(e.newId);
            if (c == r.commits.end()) continue;
            stashInternal.insert(e.newId);
            for (size_t i = 1; i < c->second.parents.size(); i++) stashInternal.insert(c->second.parents[i]);
        }
    }
    for (auto& item : r.commits) {
        Commit& c = item.second;
        if (logged.count(c.id) || stashInternal.count(c.id)) continue;
        Event e;
        e.kind = c.parents.size() > 1 ? MERGE : COMMIT;
        e.label = c.parents.size() > 1 ? "Merge commit" : "Commit";
        e.time = c.time;
        e.newId = c.id;
        e.oldId = c.parents.empty() ? "" : c.parents[0];
        e.who = c.author;
        e.title = c.message.substr(0, c.message.find('\n'));
        e.order = 0;
        r.events.push_back(e);
    }

    std::map<string, string> headFiles;
    auto hc = r.commits.find(r.headId);
    if (hc != r.commits.end()) {
        vector<Change> all;
        diffTrees(r, "", hc->second.tree, "", all, 200000);
        for (Change& c : all) headFiles[c.path] = c.newId;
    }
    vector<IndexEntry> index = readIndex(r.git / "index");
    std::set<string> inIndex, conflicted;
    for (IndexEntry& e : index) {
        inIndex.insert(e.path);
        if (e.stage) { conflicted.insert(e.path); continue; }
        auto old = headFiles.find(e.path);
        if (old != headFiles.end() && old->second == e.id) continue;
        r.staged.push_back({old == headFiles.end() ? 'A' : 'M', e.path, old == headFiles.end() ? "" : old->second, e.id});
    }
    if (!index.empty() || fs::exists(r.git / "index", ec))
        for (auto& f : headFiles) if (!inIndex.count(f.first)) r.staged.push_back({'D', f.first, f.second, ""});
    r.conflicts.assign(conflicted.begin(), conflicted.end());
    for (Change& c : r.staged) {
        Event e;
        e.kind = ADD;
        e.label = c.status == 'D' ? "Staged delete" : "Add";
        e.path = c.path;
        e.title = (c.status == 'A' ? "new file: " : c.status == 'M' ? "modified: " : "deleted: ") + c.path;
        e.oldId = c.oldId;
        e.newId = c.newId;
        e.ref = "index";
        e.time = c.newId.empty() ? 0 : modifiedTime(loosePath(r, c.newId));
        if (!e.time) e.time = modifiedTime(r.git / "index");
        e.order = order++;
        r.events.push_back(e);
    }

    const char* markers[][2] = {{"MERGE_HEAD", "Merge in progress"}, {"rebase-merge", "Rebase in progress"}, {"rebase-apply", "Rebase in progress"},
                                {"CHERRY_PICK_HEAD", "Cherry-pick in progress"}, {"REVERT_HEAD", "Revert in progress"}, {"BISECT_LOG", "Bisect in progress"}};
    for (auto& m : markers) if (fs::exists(r.git / m[0], ec)) r.states.push_back(m[1]);

    for (fs::recursive_directory_iterator it(r.git, fs::directory_options::skip_permission_denied, ec), end; !ec && it != end && r.files.size() < 50000; it.increment(ec))
        if (it->is_regular_file(ec)) r.files.push_back({it->path().lexically_relative(r.git).generic_string(), it->file_size(ec)});
    std::sort(r.files.begin(), r.files.end(), [](const GitFile& a, const GitFile& b) { return a.path < b.path; });
    buildGraph(r);
}

string fingerprint(const Repo& r) {
    std::ostringstream s;
    std::error_code ec;
    auto add = [&](const fs::path& p) {
        struct stat st;
        if (stat(p.string().c_str(), &st) != 0) return;
        s << p.filename().string() << ':' << (long long)st.st_mtime << ':' << (long long)st.st_size << ';';
#if defined(__linux__)
        s << st.st_mtim.tv_nsec << ';';
#endif
    };
    for (const char* n : {"HEAD", "index", "FETCH_HEAD", "ORIG_HEAD", "MERGE_HEAD", "logs/HEAD"}) add(r.git / n);
    add(r.common / "packed-refs");
    add(r.common / "config");
    add(r.common / "objects" / "pack");
    for (const char* dir : {"refs", "logs/refs"})
        for (fs::recursive_directory_iterator it(r.common / dir, ec), end; !ec && it != end; it.increment(ec)) add(it->path());
    return s.str();
}

string formatTime(long long t, const char* pattern = "%d %b %Y  %H:%M") {
    if (t <= 0) return "unknown time";
    time_t v = (time_t)t;
    std::tm* tm = std::localtime(&v);
    if (!tm) return "unknown time";
    char buf[64];
    std::strftime(buf, sizeof buf, pattern, tm);
    return buf;
}

string relativeTime(long long t) {
    long long d = (long long)std::time(nullptr) - t;
    if (t <= 0) return "";
    if (d < 60) return "just now";
    if (d < 3600) return std::to_string(d / 60) + " min ago";
    if (d < 86400) return std::to_string(d / 3600) + " h ago";
    if (d < 86400 * 60) return std::to_string(d / 86400) + " days ago";
    return formatTime(t, "%b %Y");
}

struct Theme { sf::Color bg, card, hover, selected, line, text, muted, accent; };

const Theme lightTheme = {{244,246,250}, {255,255,255}, {238,242,250}, {228,236,253}, {218,223,233}, {28,33,48}, {86,95,115}, {55,90,205}};
const Theme darkTheme = {{18,21,28}, {28,32,42}, {37,43,56}, {44,55,82}, {52,59,75}, {232,236,245}, {165,174,193}, {135,170,255}};

const sf::Color kindColor[KINDS] = {{55,105,215}, {30,135,90}, {125,75,200}, {0,128,145}, {70,110,140}, {180,70,140}, {160,105,0}, {195,70,55}, {110,100,90}, {130,115,0}, {85,85,200}};

enum View { TIMELINE, GRAPH, CHANGES, FILES, VIEWS };

struct App {
    sf::RenderWindow window;
    sf::Font font, mono;
    std::unique_ptr<Repo> repo, pending;
    std::map<string, Event> adds;
    std::atomic<bool> loaded{false};
    bool loading = false, dirty = true, dark = false, typingSearch = false, typingPath = false, detailOnly = false;
    string path, loadingPath, stamp;
    sf::String search, pathText;
    View view = TIMELINE;
    bool enabled[KINDS];
    float scale = 1.f, scroll = 0, target = 0, detailScroll = 0;
    int selected = 0;
    vector<int> shown;
    vector<std::pair<sf::FloatRect, std::function<void()>>> hits;
    sf::FloatRect listArea, detailArea;
    float rowHeight = 60, contentHeight = 0, detailHeight = 0;
    string detailKey;
    vector<std::pair<string, int>> detail;
    sf::Vector2f mouse;
};

const Theme& theme(const App& a) { return a.dark ? darkTheme : lightTheme; }

unsigned fontSize(const App& a, int base) { return (unsigned)std::lround(base * a.scale); }

sf::String utf(const string& s) { return sf::String::fromUtf8(s.begin(), s.end()); }

float textWidth(const sf::Font& f, const sf::String& s, unsigned size) {
    float w = 0;
    for (size_t i = 0; i < s.getSize(); i++) w += f.getGlyph(s[i], size, false).advance;
    return w;
}

float drawText(App& a, const sf::String& s, float x, float y, int base, sf::Color color, float maxWidth = 1e6f, bool bold = false, bool useMono = false) {
    const sf::Font& f = useMono ? a.mono : a.font;
    unsigned size = fontSize(a, base);
    sf::String out;
    float w = 0, dots = textWidth(f, "...", size);
    for (size_t i = 0; i < s.getSize() && s[i] != '\n'; i++) {
        sf::Uint32 c = s[i] == '\t' ? ' ' : s[i];
        float step = f.getGlyph(c, size, bold).advance;
        if (w + step > maxWidth) {
            while (!out.isEmpty() && w + dots > maxWidth) {
                w -= f.getGlyph(out[out.getSize() - 1], size, bold).advance;
                out.erase(out.getSize() - 1);
            }
            out += "...";
            w += dots;
            break;
        }
        out += c;
        w += step;
    }
    sf::Text t(out, f, size);
    t.setFillColor(color);
    if (bold) t.setStyle(sf::Text::Bold);
    t.setPosition(std::round(x), std::round(y));
    a.window.draw(t);
    return w;
}

void drawBox(App& a, sf::FloatRect r, sf::Color fill, float radius = 10, sf::Color border = sf::Color::Transparent) {
    if (r.width <= 0 || r.height <= 0) return;
    radius = std::min(radius, std::min(r.width, r.height) / 2);
    sf::ConvexShape s(32);
    float cx[4] = {r.left + r.width - radius, r.left + radius, r.left + radius, r.left + r.width - radius};
    float cy[4] = {r.top + r.height - radius, r.top + r.height - radius, r.top + radius, r.top + radius};
    for (int i = 0; i < 32; i++) {
        int corner = i / 8;
        float angle = (corner * 90 + (i % 8) * 90.f / 7) * 3.14159265f / 180;
        s.setPoint(i, {cx[corner] + std::cos(angle) * radius, cy[corner] + std::sin(angle) * radius});
    }
    s.setFillColor(fill);
    if (border.a) { s.setOutlineThickness(1); s.setOutlineColor(border); }
    a.window.draw(s);
}

void drawDot(App& a, float x, float y, float radius, sf::Color color) {
    sf::CircleShape c(radius);
    c.setOrigin(radius, radius);
    c.setPosition(x, y);
    c.setFillColor(color);
    a.window.draw(c);
}

void drawLine(App& a, float x1, float y1, float x2, float y2, sf::Color color) {
    float dx = x2 - x1, dy = y2 - y1;
    sf::RectangleShape l({std::sqrt(dx * dx + dy * dy), 2});
    l.setOrigin(0, 1);
    l.setPosition(x1, y1);
    l.setRotation(std::atan2(dy, dx) * 180 / 3.14159265f);
    l.setFillColor(color);
    a.window.draw(l);
}

float button(App& a, const string& label, float x, float y, bool active, std::function<void()> action, sf::Color mark = sf::Color::Transparent) {
    float extra = mark.a ? 16.f : 0.f;
    float w = textWidth(a.font, utf(label), fontSize(a, 14)) + 26 + extra;
    float h = std::round(32 * a.scale);
    sf::FloatRect r(x, y, w, h);
    const Theme& t = theme(a);
    drawBox(a, r, active ? t.selected : r.contains(a.mouse) ? t.hover : t.card, h / 2, active ? t.accent : t.line);
    if (mark.a) drawDot(a, x + 15, y + h / 2, 5, active ? mark : t.line);
    drawText(a, utf(label), x + 13 + extra, y + h / 2 - fontSize(a, 14) * 0.65f, 14, active ? t.text : t.muted);
    a.hits.push_back({r, action});
    return w;
}

void clip(App& a, sf::FloatRect r) {
    sf::Vector2u s = a.window.getSize();
    sf::View v(r);
    v.setViewport({r.left / s.x, r.top / s.y, r.width / s.x, r.height / s.y});
    a.window.setView(v);
}

void unclip(App& a) {
    sf::Vector2u s = a.window.getSize();
    a.window.setView(sf::View(sf::FloatRect(0, 0, (float)s.x, (float)s.y)));
}

string lower(string s) {
    for (char& c : s) c = (char)std::tolower((unsigned char)c);
    return s;
}

string bytes(const sf::String& s) {
    auto u = s.toUtf8();
    return string(u.begin(), u.end());
}

void refilter(App& a) {
    a.shown.clear();
    Repo& r = *a.repo;
    string q = lower(bytes(a.search));
    auto match = [&](const string& text) { return q.empty() || lower(text).find(q) != string::npos; };
    if (a.view == TIMELINE) {
        for (int i = 0; i < (int)r.events.size(); i++) {
            Event& e = r.events[i];
            if (a.enabled[e.kind] && match(e.label + " " + e.title + " " + e.ref + " " + e.who + " " + e.newId)) a.shown.push_back(i);
        }
    } else if (a.view == GRAPH) {
        for (int i = 0; i < (int)r.graph.size(); i++) {
            Commit& c = r.commits[r.graph[i].id];
            if (match(c.message + " " + c.author + " " + c.id)) a.shown.push_back(i);
        }
    } else if (a.view == CHANGES) {
        for (int i = 0; i < (int)r.staged.size(); i++) if (match(r.staged[i].path)) a.shown.push_back(i);
    } else {
        for (int i = 0; i < (int)r.files.size(); i++) if (match(r.files[i].path)) a.shown.push_back(i);
    }
    a.selected = std::max(0, std::min(a.selected, (int)a.shown.size() - 1));
    a.detailKey.clear();
    a.dirty = true;
}

void resetList(App& a) {
    a.selected = 0;
    a.scroll = a.target = a.detailScroll = 0;
    a.detailOnly = false;
    refilter(a);
}

sf::Thread* loader = nullptr;

void startLoad(App& a, const string& path) {
    if (a.loading) return;
    a.loading = true;
    a.loaded = false;
    a.loadingPath = path;
    a.pending = std::make_unique<Repo>();
    delete loader;
    loader = new sf::Thread([&a]() {
        loadRepo(*a.pending, a.loadingPath);
        a.loaded = true;
    });
    loader->launch();
    a.dirty = true;
}

void finishLoad(App& a) {
    loader->wait();
    a.loading = false;
    bool same = a.repo && a.repo->git == a.pending->git;
    if (!same) a.adds.clear();
    a.repo = std::move(a.pending);
    Repo& r = *a.repo;
    for (Event& e : r.events) if (e.kind == ADD) a.adds.emplace(e.path + e.newId + e.label, e);
    r.events.erase(std::remove_if(r.events.begin(), r.events.end(), [](const Event& e) { return e.kind == ADD; }), r.events.end());
    for (auto& item : a.adds) r.events.push_back(item.second);
    std::stable_sort(r.events.begin(), r.events.end(), [](const Event& x, const Event& y) {
        return x.time != y.time ? x.time > y.time : x.order > y.order;
    });
    if (r.error.empty()) { a.path = r.work.string(); a.stamp = fingerprint(r); }
    else a.path = a.loadingPath;
    a.window.setTitle("Git Timeline - " + a.path);
    if (same) refilter(a); else resetList(a);
}

void addLines(App& a, const string& text, int style, int limit = 400) {
    std::istringstream in(text);
    string line;
    while (limit-- > 0 && std::getline(in, line)) a.detail.push_back({line, style});
}

bool isText(const string& s) { return s.substr(0, 4000).find('\0') == string::npos; }

void describeCommit(App& a, const string& id) {
    Repo& r = *a.repo;
    auto found = r.commits.find(id);
    if (found == r.commits.end()) return;
    Commit& c = found->second;
    a.detail.push_back({"Commit " + c.id.substr(0, 10), 1});
    a.detail.push_back({c.author + " <" + c.email + ">", 0});
    a.detail.push_back({formatTime(c.time), 0});
    a.detail.push_back({"", 0});
    addLines(a, c.message, 0, 40);
    a.detail.push_back({"", 0});
    string parentTree;
    if (!c.parents.empty()) {
        auto p = r.commits.find(c.parents[0]);
        if (p != r.commits.end()) parentTree = p->second.tree;
    }
    vector<Change> changes;
    diffTrees(r, parentTree, c.tree, "", changes, 300);
    a.detail.push_back({"Files changed: " + std::to_string(changes.size()) + (changes.size() == 300 ? "+" : ""), 1});
    for (Change& ch : changes) a.detail.push_back({string(1, ch.status) + "  " + ch.path, 2});
}

string explain(const string& p) {
    if (p == "HEAD") return "Points to the branch or commit you have checked out.";
    if (p == "index") return "The staging area: what the next commit will contain.";
    if (p == "config") return "Settings for this repository, including remotes.";
    if (p == "packed-refs") return "Many branch and tag pointers stored in one file.";
    if (p == "FETCH_HEAD") return "What the last fetch or pull downloaded.";
    if (p == "ORIG_HEAD") return "Where HEAD was before a risky operation.";
    if (p == "COMMIT_EDITMSG") return "The message of the latest commit you wrote.";
    if (startsWith(p, "logs/")) return "Reflog: a local diary of every move of a ref.";
    if (startsWith(p, "refs/")) return "A ref: the commit id that a branch or tag points to.";
    if (startsWith(p, "hooks/")) return "A script Git can run at certain moments.";
    if (startsWith(p, "objects/pack/")) return "Packed objects: many objects compressed together.";
    if (startsWith(p, "objects/")) return "A compressed object: commit, tree, blob or tag.";
    return "A Git support file.";
}

void buildDetail(App& a) {
    Repo& r = *a.repo;
    string key = std::to_string(a.view) + ":" + std::to_string(a.shown.empty() ? -1 : a.shown[a.selected]);
    if (key == a.detailKey) return;
    a.detailKey = key;
    a.detail.clear();
    a.detailScroll = 0;
    if (a.shown.empty()) return;
    int i = a.shown[a.selected];
    if (a.view == TIMELINE) {
        Event& e = r.events[i];
        a.detail.push_back({e.label, 1});
        addLines(a, e.title, 0);
        a.detail.push_back({formatTime(e.time) + (e.time ? "  (" + relativeTime(e.time) + ")" : ""), 0});
        if (!e.ref.empty()) a.detail.push_back({"Ref: " + e.ref, 0});
        if (!e.who.empty()) a.detail.push_back({"By: " + e.who, 0});
        if (e.oldId.size() == 40 && e.oldId.find_first_not_of('0') != string::npos) a.detail.push_back({"Before: " + e.oldId.substr(0, 10), 2});
        if (e.newId.size() == 40) a.detail.push_back({"After:  " + e.newId.substr(0, 10), 2});
        a.detail.push_back({"", 0});
        if (e.kind == ADD) {
            Object o = readObject(r, e.newId);
            if (o.type == "blob" && isText(o.data)) {
                a.detail.push_back({"Staged content", 1});
                addLines(a, o.data.substr(0, 20000), 2, 200);
            }
        } else describeCommit(a, e.newId);
    } else if (a.view == GRAPH) {
        describeCommit(a, r.graph[i].id);
    } else if (a.view == CHANGES) {
        Change& c = r.staged[i];
        a.detail.push_back({c.path, 1});
        Object o = readObject(r, c.status == 'D' ? c.oldId : c.newId);
        a.detail.push_back({c.status == 'D' ? "Content being deleted" : "Staged content", 0});
        a.detail.push_back({"", 0});
        if (isText(o.data)) addLines(a, o.data.substr(0, 20000), 2);
        else a.detail.push_back({"Binary file, " + std::to_string(o.data.size()) + " bytes", 0});
    } else {
        GitFile& f = r.files[i];
        a.detail.push_back({f.path, 1});
        a.detail.push_back({explain(f.path), 0});
        a.detail.push_back({std::to_string(f.size) + " bytes, changed " + formatTime(modifiedTime(r.git / f.path)), 0});
        a.detail.push_back({"", 0});
        if (startsWith(f.path, "objects/") && f.path.size() == 49 && f.path[10] == '/') {
            Object o = parseLoose(r.git / f.path);
            a.detail.push_back({"Type: " + o.type, 1});
            if (o.type == "tree") {
                for (Entry& e : readTree(r, f.path.substr(8, 2) + f.path.substr(11))) a.detail.push_back({e.mode + "  " + e.id.substr(0, 8) + "  " + e.name, 2});
            } else if (isText(o.data)) addLines(a, o.data.substr(0, 20000), 2);
            else a.detail.push_back({"Binary content", 0});
        } else if (f.path == "index") {
            for (IndexEntry& e : readIndex(r.git / "index")) {
                if (a.detail.size() > 600) break;
                a.detail.push_back({e.id.substr(0, 8) + "  " + e.path, 2});
            }
        } else {
            string data = readFile(r.git / f.path, 20000);
            if (isText(data)) addLines(a, data, 2);
            else a.detail.push_back({"Binary file (no text preview)", 0});
        }
    }
}

float drawHeader(App& a, float width) {
    const Theme& t = theme(a);
    Repo& r = *a.repo;
    float pad = 20, s = a.scale;
    drawText(a, "Git Timeline", pad, 12, 24, t.text, 1e6f, true);
    float x = width - pad;
    auto right = [&](const string& label, std::function<void()> action) {
        x -= textWidth(a.font, utf(label), fontSize(a, 14)) + 26;
        button(a, label, x, 14, false, action);
        x -= 8;
    };
    right(a.dark ? "Light" : "Dark", [&a]() { a.dark = !a.dark; });
    right("A+", [&a]() { a.scale = std::min(1.6f, a.scale + 0.1f); });
    right("A-", [&a]() { a.scale = std::max(0.8f, a.scale - 0.1f); });
    right("Open", [&a]() { a.typingPath = true; a.pathText = sf::String(a.path); });
    float y = 12 + 34 * s;
    string info = a.path;
    if (r.error.empty()) {
        info = "On " + r.head + "   |   " + std::to_string(r.commits.size()) + " commits   |   " + std::to_string(r.staged.size()) + " staged   |   " + a.path;
        for (auto& st : r.states) info = st + "   |   " + info;
        if (!r.conflicts.empty()) info = std::to_string(r.conflicts.size()) + " conflicts   |   " + info;
    }
    if (a.loading) info = "Loading...   |   " + info;
    drawText(a, utf(info), pad, y, 13, t.muted, width - pad * 2);
    y += 24 * s;
    if (!r.remotes.empty()) {
        drawText(a, utf("Remote: " + r.remotes[0]), pad, y, 13, t.muted, width - pad * 2);
        y += 22 * s;
    }
    y += 6;
    const char* names[VIEWS] = {"1 Timeline", "2 Graph", "3 Staged", "4 .git files"};
    x = pad;
    for (int i = 0; i < VIEWS; i++) x += button(a, names[i], x, y, a.view == i, [&a, i]() { a.view = (View)i; resetList(a); }) + 8;
    float boxWidth = std::min(320.f, width - x - pad - 8);
    if (boxWidth > 120) {
        sf::FloatRect box(width - pad - boxWidth, y, boxWidth, 32 * s);
        drawBox(a, box, t.card, 8, a.typingSearch ? t.accent : t.line);
        sf::String shown = a.search;
        if (a.typingSearch) shown += "|";
        drawText(a, shown.isEmpty() ? sf::String("Search  ( / )") : shown, box.left + 12, y + 6 * s, 14, shown.isEmpty() ? t.muted : t.text, boxWidth - 24);
        a.hits.push_back({box, [&a]() { a.typingSearch = true; }});
    }
    y += 42 * s;
    if (a.view == TIMELINE) {
        int counts[KINDS] = {0};
        for (Event& e : r.events) counts[e.kind]++;
        x = pad;
        for (int k = 0; k < KINDS; k++) {
            string label = string(kindName[k]) + " " + std::to_string(counts[k]);
            if (x + textWidth(a.font, utf(label), fontSize(a, 14)) + 42 > width - pad) { x = pad; y += 38 * s; }
            x += button(a, label, x, y, a.enabled[k], [&a, k]() { a.enabled[k] = !a.enabled[k]; resetList(a); }, kindColor[k]) + 6;
        }
        y += 42 * s;
        long long lo = 0, hi = 0;
        for (int i : a.shown) {
            long long v = r.events[i].time;
            if (v <= 0) continue;
            if (!lo || v < lo) lo = v;
            hi = std::max(hi, v);
        }
        if (lo && a.window.getSize().y > 560) {
            sf::FloatRect strip(pad, y, width - pad * 2, 64 * s);
            drawBox(a, strip, t.card, 10, t.line);
            float left = strip.left + 16, span = strip.width - 32;
            drawLine(a, left, y + 30 * s, left + span, y + 30 * s, t.line);
            auto place = [&](long long v) { return hi == lo ? left + span / 2 : left + span * (float)((double)(v - lo) / (double)(hi - lo)); };
            std::map<int, int> stack;
            for (int n = 0; n < (int)a.shown.size(); n++) {
                Event& e = r.events[a.shown[n]];
                if (e.time <= 0) continue;
                float px = place(e.time);
                int level = stack[(int)(px / 8)]++;
                if (level > 4) continue;
                drawDot(a, px, y + 30 * s - level * 5 * s, 4, kindColor[e.kind]);
            }
            if (!a.shown.empty() && r.events[a.shown[a.selected]].time > 0) {
                float px = place(r.events[a.shown[a.selected]].time);
                drawLine(a, px, y + 6, px, y + 40 * s, t.accent);
            }
            drawText(a, formatTime(lo, "%d %b %Y"), left, y + 42 * s, 12, t.muted);
            string end = formatTime(hi, "%d %b %Y");
            drawText(a, end, left + span - textWidth(a.font, utf(end), fontSize(a, 12)), y + 42 * s, 12, t.muted);
            a.hits.push_back({strip, [&a, lo, hi, left, span]() {
                long long wanted = lo + (long long)((double)(hi - lo) * std::max(0.f, std::min(1.f, (a.mouse.x - left) / span)));
                long long best = -1;
                for (int n = 0; n < (int)a.shown.size(); n++) {
                    long long d = std::llabs(a.repo->events[a.shown[n]].time - wanted);
                    if (best < 0 || d < best) { best = d; a.selected = n; }
                }
                a.target = a.selected * a.rowHeight - a.listArea.height / 3;
            }});
            y += 74 * s;
        }
    }
    return y;
}

void drawRow(App& a, int n, sf::FloatRect row) {
    const Theme& t = theme(a);
    Repo& r = *a.repo;
    int i = a.shown[n];
    float s = a.scale, x = row.left + 10, mid = row.top + row.height / 2, right = row.left + row.width - 12;
    sf::FloatRect inner(row.left + 4, row.top + 2, row.width - 8, row.height - 4);
    if (n == a.selected) drawBox(a, inner, t.selected, 8, t.accent);
    else if (inner.contains(a.mouse)) drawBox(a, inner, t.hover, 8);
    if (a.view == TIMELINE) {
        Event& e = r.events[i];
        drawLine(a, x + 18 * s, row.top, x + 18 * s, row.top + row.height, t.line);
        drawDot(a, x + 18 * s, mid, 15 * s, kindColor[e.kind]);
        float gw = textWidth(a.font, kindGlyph[e.kind], fontSize(a, 12));
        drawText(a, kindGlyph[e.kind], x + 18 * s - gw / 2, mid - 8 * s, 12, sf::Color::White, 1e6f, true);
        float tx = x + 46 * s;
        string when = relativeTime(e.time);
        float ww = textWidth(a.font, utf(when), fontSize(a, 12));
        drawText(a, utf(when), right - ww, row.top + 10 * s, 12, t.muted);
        drawText(a, utf(e.title.empty() ? e.label : e.title), tx, row.top + 8 * s, 15, t.text, right - tx - ww - 12);
        string sub = e.label + (e.ref.empty() ? "" : "  |  " + e.ref) + (e.newId.size() == 40 ? "  |  " + e.newId.substr(0, 7) : "") + "  |  " + formatTime(e.time);
        drawText(a, utf(sub), tx, row.top + 31 * s, 12, t.muted, right - tx);
    } else if (a.view == GRAPH) {
        GraphRow& g = r.graph[i];
        Commit& c = r.commits[g.id];
        float gap = 16 * s;
        int lanes = std::min(r.lanes, 10);
        auto lx = [&](int lane) { return x + 8 + std::min(lane, lanes - 1) * gap; };
        if (a.search.isEmpty()) {
            for (auto& l : g.lines) {
                if (l.first < 0) drawLine(a, lx(g.lane), mid, lx(l.second), row.top + row.height, kindColor[l.second % KINDS]);
                else drawLine(a, lx(l.first), row.top, lx(l.second), row.top + row.height, kindColor[l.first % KINDS]);
            }
            if (i > 0)
                for (auto& l : r.graph[i - 1].lines)
                    if (l.second == g.lane) drawLine(a, lx(g.lane), row.top, lx(g.lane), mid, kindColor[g.lane % KINDS]);
        }
        drawDot(a, lx(g.lane), mid, 6 * s, kindColor[g.lane % KINDS]);
        float tx = x + 16 + lanes * gap, px = tx;
        for (auto& ref : r.refs) {
            if (ref.second != c.id || px > right - 120) continue;
            string name = shortRef(ref.first);
            float w = std::min(150.f, textWidth(a.font, utf(name), fontSize(a, 12)) + 14);
            drawBox(a, {px, row.top + 7 * s, w, 20 * s}, t.hover, 8, t.accent);
            drawText(a, utf(name), px + 7, row.top + 9 * s, 12, t.accent, w - 12);
            px += w + 6;
        }
        drawText(a, utf(c.message.substr(0, c.message.find('\n'))), px, row.top + 8 * s, 14, t.text, right - px);
        drawText(a, utf(c.id.substr(0, 7) + "  |  " + c.author + "  |  " + formatTime(c.time)), tx, row.top + 31 * s, 12, t.muted, right - tx);
    } else if (a.view == CHANGES) {
        Change& c = r.staged[i];
        Kind k = c.status == 'A' ? ADD : c.status == 'M' ? COMMIT : REWRITE;
        string word = c.status == 'A' ? "New" : c.status == 'M' ? "Modified" : "Deleted";
        drawDot(a, x + 14, mid, 6, kindColor[k]);
        drawText(a, word, x + 30, mid - 9 * s, 13, t.muted);
        drawText(a, utf(c.path), x + 30 + 76 * s, mid - 10 * s, 15, t.text, right - x - 30 - 76 * s);
    } else {
        GitFile& f = r.files[i];
        drawText(a, utf(f.path), x + 8, mid - 9 * s, 13, t.text, right - x - 100 * s, false, true);
        string size = f.size < 1024 ? std::to_string(f.size) + " B" : std::to_string(f.size / 1024) + " KB";
        drawText(a, size, right - textWidth(a.font, size, fontSize(a, 12)), mid - 8 * s, 12, t.muted);
    }
}

void render(App& a) {
    const Theme& t = theme(a);
    a.hits.clear();
    unclip(a);
    a.window.clear(t.bg);
    float width = (float)a.window.getSize().x, height = (float)a.window.getSize().y, s = a.scale;
    if (!a.repo) {
        drawText(a, "Loading repository...", 30, 30, 18, t.text);
        a.window.display();
        return;
    }
    float y = drawHeader(a, width);
    float footer = 28 * s;
    if (!a.repo->error.empty()) {
        drawText(a, utf(a.repo->error), 20, y + 20, 16, t.text, width - 40);
        drawText(a, "Press O and type the path of a folder that has a .git directory.", 20, y + 52 * s, 14, t.muted, width - 40);
    } else {
        bool wide = width >= 900;
        if (wide) a.detailOnly = false;
        float listWidth = wide ? std::floor((width - 52) * 0.6f) : width - 40;
        a.listArea = {20, y, listWidth, height - y - footer};
        a.detailArea = wide ? sf::FloatRect(32 + listWidth, y, width - 52 - listWidth, height - y - footer) : a.listArea;
        a.rowHeight = std::round((a.view == CHANGES ? 42 : a.view == FILES ? 34 : 56) * s);
        a.contentHeight = a.shown.size() * a.rowHeight;
        if (!a.detailOnly) {
            drawBox(a, a.listArea, t.card, 12, t.line);
            clip(a, a.listArea);
            int first = std::max(0, (int)(a.scroll / a.rowHeight));
            for (int n = first; n < (int)a.shown.size(); n++) {
                float top = std::round(y + n * a.rowHeight - a.scroll);
                if (top > y + a.listArea.height) break;
                sf::FloatRect row(20, top, listWidth, a.rowHeight);
                drawRow(a, n, row);
                float cut = std::max(row.top, y), end = std::min(row.top + row.height, y + a.listArea.height);
                if (end > cut) a.hits.push_back({{row.left, cut, row.width, end - cut}, [&a, n, wide]() {
                    a.selected = n;
                    a.detailScroll = 0;
                    if (!wide) a.detailOnly = true;
                }});
            }
            if (a.shown.empty()) drawText(a, a.view == CHANGES && a.search.isEmpty() ? "Nothing staged. Run git add and it appears here." : "No matches. Check the search box and filters.", 40, y + 20, 15, t.muted, listWidth - 40);
            unclip(a);
            if (a.contentHeight > a.listArea.height) {
                float h = std::max(30.f, a.listArea.height * a.listArea.height / a.contentHeight);
                float top = y + (a.listArea.height - h) * (a.scroll / (a.contentHeight - a.listArea.height));
                drawBox(a, {20 + listWidth - 6, top, 4, h}, t.muted, 2);
            }
        }
        if (wide || a.detailOnly) {
            buildDetail(a);
            drawBox(a, a.detailArea, t.card, 12, t.line);
            clip(a, a.detailArea);
            float dy = y + 14 - a.detailScroll, line = std::round(22 * s);
            if (a.detailOnly && a.detailScroll < 20 * s) {
                button(a, "< Back", a.detailArea.left + 16, dy, false, [&a]() { a.detailOnly = false; });
                dy += 42 * s;
            }
            for (auto& d : a.detail) {
                if (dy > y - line && dy < y + a.detailArea.height)
                    drawText(a, utf(d.first), a.detailArea.left + 16, dy, d.second == 1 ? 17 : d.second == 2 ? 13 : 14,
                             d.second == 1 ? t.accent : t.text, a.detailArea.width - 30, d.second == 1, d.second == 2);
                dy += line;
            }
            a.detailHeight = a.detail.size() * line + 28 + (a.detailOnly ? 42 * s : 0);
            unclip(a);
        }
    }
    drawText(a, "Up/Down select   Enter details   Tab next view   / search   O open   F5 reload   T theme   +/- text size", 20, height - footer + 6, 12, t.muted, width - 40);
    if (a.typingPath) {
        sf::RectangleShape shade({width, height});
        shade.setFillColor({0, 0, 0, 130});
        a.window.draw(shade);
        sf::FloatRect box(width / 2 - std::min(width - 40, 640.f) / 2, height / 2 - 70, std::min(width - 40, 640.f), 140 * s);
        drawBox(a, box, t.card, 14, t.accent);
        drawText(a, "Open repository folder", box.left + 20, box.top + 16, 18, t.text, box.width - 40, true);
        drawText(a, a.pathText + "|", box.left + 20, box.top + 56 * s, 15, t.text, box.width - 40);
        drawText(a, "Enter to open, Esc to cancel, Ctrl+V to paste", box.left + 20, box.top + 100 * s, 13, t.muted, box.width - 40);
    }
    a.window.display();
}

void moveSelection(App& a, int step) {
    if (a.shown.empty()) return;
    a.selected = std::max(0, std::min((int)a.shown.size() - 1, a.selected + step));
    float top = a.selected * a.rowHeight;
    if (top < a.target) a.target = top;
    if (top + a.rowHeight > a.target + a.listArea.height) a.target = top + a.rowHeight - a.listArea.height;
}

void handle(App& a, const sf::Event& e) {
    a.dirty = true;
    if (e.type == sf::Event::Closed) a.window.close();
    if (e.type == sf::Event::MouseMoved) a.mouse = {(float)e.mouseMove.x, (float)e.mouseMove.y};
    if (!a.repo) return;
    if (e.type == sf::Event::MouseButtonPressed && e.mouseButton.button == sf::Mouse::Left && !a.typingPath) {
        a.mouse = {(float)e.mouseButton.x, (float)e.mouseButton.y};
        a.typingSearch = false;
        for (int i = (int)a.hits.size() - 1; i >= 0; i--)
            if (a.hits[i].first.contains(a.mouse)) {
                auto action = a.hits[i].second;
                action();
                break;
            }
    }
    if (e.type == sf::Event::MouseWheelScrolled) {
        float move = -e.mouseWheelScroll.delta * 70;
        sf::Vector2f p((float)e.mouseWheelScroll.x, (float)e.mouseWheelScroll.y);
        bool wide = a.window.getSize().x >= 900;
        if ((wide && a.detailArea.contains(p)) || a.detailOnly)
            a.detailScroll = std::max(0.f, std::min(a.detailScroll + move, std::max(0.f, a.detailHeight - a.detailArea.height)));
        else a.target += move;
    }
    if (e.type == sf::Event::TextEntered && (a.typingPath || a.typingSearch)) {
        sf::String& field = a.typingPath ? a.pathText : a.search;
        sf::Uint32 c = e.text.unicode;
        if (c == 8) { if (!field.isEmpty()) field.erase(field.getSize() - 1); }
        else if (c >= 32 && c != 127) field += c;
        else return;
        if (a.typingSearch) resetList(a);
    } else if (e.type == sf::Event::TextEntered) {
        sf::Uint32 c = e.text.unicode;
        if (c == '/') a.typingSearch = true;
        if (c == 'o' || c == 'O') { a.typingPath = true; a.pathText = sf::String(a.path); }
        if (c == 't' || c == 'T') a.dark = !a.dark;
        if (c == '+' || c == '=') a.scale = std::min(1.6f, a.scale + 0.1f);
        if (c == '-') a.scale = std::max(0.8f, a.scale - 0.1f);
        if (c >= '1' && c <= '4') { a.view = (View)(c - '1'); resetList(a); }
    }
    if (e.type != sf::Event::KeyPressed) return;
    sf::Keyboard::Key k = e.key.code;
    if (a.typingPath) {
        if (k == sf::Keyboard::Escape) a.typingPath = false;
        if (k == sf::Keyboard::V && e.key.control) a.pathText += sf::Clipboard::getString();
        if (k == sf::Keyboard::A && e.key.control) a.pathText.clear();
        if (k == sf::Keyboard::Enter) {
            string p = a.pathText.toAnsiString();
            p = trim(p);
            if (p.size() > 1 && p.front() == '"' && p.back() == '"') p = p.substr(1, p.size() - 2);
            a.typingPath = false;
            startLoad(a, p);
        }
        return;
    }
    if (k == sf::Keyboard::Escape) {
        if (a.detailOnly) a.detailOnly = false;
        else { a.typingSearch = false; a.search.clear(); resetList(a); }
    }
    if (k == sf::Keyboard::Enter) { a.typingSearch = false; if (a.window.getSize().x < 900) a.detailOnly = !a.detailOnly; }
    if (k == sf::Keyboard::Tab) { a.view = (View)((a.view + (e.key.shift ? VIEWS - 1 : 1)) % VIEWS); resetList(a); }
    if (k == sf::Keyboard::F5) startLoad(a, a.path);
    if (k == sf::Keyboard::Down) moveSelection(a, 1);
    if (k == sf::Keyboard::Up) moveSelection(a, -1);
    if (k == sf::Keyboard::PageDown) moveSelection(a, (int)(a.listArea.height / a.rowHeight));
    if (k == sf::Keyboard::PageUp) moveSelection(a, -(int)(a.listArea.height / a.rowHeight));
    if (k == sf::Keyboard::Home) moveSelection(a, -(int)a.shown.size());
    if (k == sf::Keyboard::End) moveSelection(a, (int)a.shown.size());
}

bool loadFont(sf::Font& font, const vector<string>& paths) {
    std::error_code ec;
    for (const string& p : paths)
        if (fs::exists(p, ec) && font.loadFromFile(p)) return true;
    return false;
}

int main(int argc, char** argv) {
    string start = argc > 1 ? argv[1] : ".";
    if (argc > 2 && string(argv[2]) == "--dump") {
        Repo r;
        loadRepo(r, start);
        if (!r.error.empty()) { std::cout << r.error << "\n"; return 1; }
        std::cout << "branch " << r.head << " commits " << r.commits.size() << " staged " << r.staged.size() << " conflicts " << r.conflicts.size() << "\n";
        for (Event& e : r.events) std::cout << e.label << " | " << e.ref << " | " << e.newId.substr(0, std::min<size_t>(7, e.newId.size())) << " | " << e.title << "\n";
        return 0;
    }
    static App app;
    for (bool& b : app.enabled) b = true;
    if (!loadFont(app.font, {"font.ttf", "C:/Windows/Fonts/segoeui.ttf", "C:/Windows/Fonts/arial.ttf", "/System/Library/Fonts/Supplemental/Arial.ttf",
                             "/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf", "/usr/share/fonts/TTF/DejaVuSans.ttf"})) {
        std::cerr << "No font found. Put a .ttf file named font.ttf next to the program.\n";
        return 1;
    }
    if (!loadFont(app.mono, {"mono.ttf", "C:/Windows/Fonts/consola.ttf", "/System/Library/Fonts/Supplemental/Courier New.ttf",
                             "/usr/share/fonts/truetype/dejavu/DejaVuSansMono.ttf", "/usr/share/fonts/TTF/DejaVuSansMono.ttf"}))
        app.mono = app.font;
    sf::ContextSettings settings;
    settings.antialiasingLevel = 4;
    sf::VideoMode desktop = sf::VideoMode::getDesktopMode();
    app.window.create(sf::VideoMode(std::min(1280u, desktop.width), std::min(800u, desktop.height - 60)), "Git Timeline", sf::Style::Default, settings);
    app.window.setVerticalSyncEnabled(true);
    startLoad(app, start);
    sf::Clock watch, frame;
    while (app.window.isOpen()) {
        sf::Event e;
        while (app.window.pollEvent(e)) handle(app, e);
        if (app.loading && app.loaded) finishLoad(app);
        if (!app.loading && app.repo && app.repo->error.empty() && watch.getElapsedTime().asSeconds() > 1) {
            watch.restart();
            if (fingerprint(*app.repo) != app.stamp) startLoad(app, app.path);
        }
        float dt = std::min(0.05f, frame.restart().asSeconds());
        float limit = std::max(0.f, app.contentHeight - app.listArea.height);
        app.target = std::max(0.f, std::min(app.target, limit));
        if (std::fabs(app.target - app.scroll) > 0.5f) {
            app.scroll += (app.target - app.scroll) * std::min(1.f, dt * 18);
            app.dirty = true;
        } else app.scroll = app.target;
        if (app.dirty && app.window.isOpen()) {
            app.dirty = false;
            render(app);
            if (app.repo && app.shown.size() && app.contentHeight == 0) app.dirty = true;
        } else sf::sleep(sf::milliseconds(12));
    }
    if (loader) loader->wait();
    delete loader;
    return 0;
}
