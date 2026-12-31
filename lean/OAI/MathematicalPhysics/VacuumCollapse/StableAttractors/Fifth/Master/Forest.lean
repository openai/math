module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master.Program
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice

/-!
# Compiling the master oscillator

Global compiler to meet the central machine contract.

* Layout routing: `Line`, `Batch`, `Layer`. One layer puts
  single-output gates in parallel to provide a batch of jobs,
  collating the upstream requests.
* `Forest`: compile a forest of saturation trees from `Program`,
  assuming synchronized front end. Namely: compile from batch
  of jobs for a layer at any height. See `Forest.Success`.
* `Forest.Order`: choose the root jobs (feedback + final send)
  and close the loop. Get `Forest.blueprint`.
* `Sync`: the synchronized front end (compiler for height zero,
  `Sync.start`). Two grids; then the rectangle trick.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master

set_option autoImplicit false

@[expose] public section
noncomputable section

open Studio
variable [Epoch]

/-! ## Composition and routing

A `Line` has no hidden cut outputs. We need only sequential
composition, gluing the entire docket (fresh wires), and
single-gate or parallel-gate lines.
-/

/-- Layout invariant from input to output multiset, root `r` for addresses. -/
structure Line (r : ℋ Addr) (xs ys : ℋ (Multiset Socket)) (d : ℋ ℕ) (l : ℋ Layout) : Prop where
  build : Build .bank r xs ys d l
  cuts : Ev (∀ s ∈ l.gives, s.cut → s ∈ ys)

namespace Line
variable {r : ℋ Addr} {xs ys zs : ℋ (Multiset Socket)} {d : ℋ ℕ} {l k : ℋ Layout}

theorem congr (h : Line r xs ys d l) {xs' ys' : ℋ (Multiset Socket)}
    (hx : Ev (xs = xs')) (hy : Ev (ys = ys')) : Line r xs' ys' d l where
  build := h.build.ports_congr hx hy
  cuts := by evt [h.cuts, hy] with h hy; rwa [← hy]

theorem seq (hl : Line (r.child false) xs ys d l) (hk : Line (r.child true) ys zs 1 k)
    (hp : Ev (FreshWires r ys)) : Line r xs zs (d+2) (l+k) where
  build := by
    simpa only [zero_add, add_zero] using
      (hl.build.ports_congr (.all rfl) (.all (add_zero _).symm)).seq
      (hk.build.ports_congr (.all (add_zero _).symm) (.all rfl)) hp
  cuts := by
    evt [hl.cuts, hk.cuts, hp] with hl hk hp
    intro s hs hc
    rw [Layout.gives, Multiset.add_bind, Multiset.mem_add] at hs
    rcases hs with hs | hs
    · have := (hp.2 s (hl s hs hc)).2
      simp [hc] at this
    · exact hk s hs hc

theorem singleton {g : ℋ Gate} (hv : GateValid g) (ha : Ev (g.addr = r))
    (hz : Ev (g.zone = .bank)) :
    Line r g.take g.give 1 {g} where
  build := .singleton hv (by evt [hz]; rw [hz]; trivial)
    (by evt [ha]; rw [ha]; exact List.suffix_rfl)
  cuts := by
    evt []
    rw [Layout.gives, Multiset.singleton_bind]
    exact fun _ h _ => h

def parBoard (s : Finset Addr) (g : Addr → Gate) : Layout :=
  ∑ i ∈ s, {g i}

theorem par {s : ℋ (Finset Addr)} {g : ℋ (Addr → Gate)} (hs : Small s.card)
    (hv : ∀ i : ℋ Addr, Ev (i ∈ s) → GateValid (g i))
    (he : Ev (∀ i ∈ s, (g i).addr = r.child i ∧ (g i).zone = .bank)) :
    Line r (∑ i ∈ s, (g i).take) (∑ i ∈ s, (g i).give) 1 (parBoard s g) where
  build := by
    refine Build.par hs (fun i hi => (singleton (hv i hi) ?_ ?_).build)
    · evt [he, hi]; exact (he i hi).1
    · evt [he, hi]; exact (he i hi).2
  cuts := by
    evt []
    intro a ha _
    obtain ⟨q, hq, ha⟩ := Multiset.mem_bind.mp ha
    obtain ⟨i, hi, hq⟩ := Multiset.mem_sum.mp hq
    obtain rfl := Multiset.mem_singleton.mp hq
    exact Multiset.mem_sum.mpr ⟨i, hi, ha⟩

end Line

/-- Finite family (of requests), indexed by addresses. -/
structure Batch (α : Type) where
  ids : Finset Addr
  req : Addr → α

namespace Batch
open Finset
variable {α : Type}
omit [Epoch]

/-- Sockets requested, with multiplicity. -/
def footprint (b : Batch α) (sock : α → Socket) : Multiset Socket :=
  b.ids.val.map (fun i => sock (b.req i))

theorem mem_footprint {b : Batch α} {sock : α → Socket} {s : Socket} :
    s ∈ b.footprint sock ↔ ∃ i ∈ b.ids, sock (b.req i) = s :=
  Multiset.mem_map

theorem footprint_sum (b : Batch α) (sock : α → Socket) :
    b.footprint sock = ∑ i ∈ b.ids, ({sock (b.req i)} : Multiset Socket) := by
  rw [← Multiset.sum_map_singleton (b.footprint sock), footprint, Multiset.map_map]; rfl

/-- Distinct keys for demands (job index, input port). -/
def tag (i a : Addr) : Addr := Encodable.encode i :: a

def top (a : Addr) : Addr := (Encodable.decode (a.headD 0)).getD []

@[simp] theorem top_tag (i a : Addr) : top (tag i a) = i := by simp [top, tag]
@[simp] theorem tail_tag (i a : Addr) : (tag i a).tail = a := rfl

end Batch

open Program

/-- One gate per job; `need` at that job gives a request of type
`α` per input port. In this generic construction we only use
the socket `sock` of each such request. We will use Jobs as
requests in saturation; Tickets when synchronizing. -/
structure Layer (α : Type) where
  gate : Addr → Gate
  need : Addr → Addr → α

namespace Layer
open Batch Finset
variable {α : Type}
section
omit [Epoch]
variable (w : Layer α) (b : Batch Job)

def board : Layout := Line.parBoard b.ids w.gate

theorem mem {i : Addr} (hi : i ∈ b.ids) : w.gate i ∈ w.board b :=
  Multiset.mem_sum.mpr ⟨i, hi, Multiset.mem_singleton_self _⟩

/-- Gather the upstream requests into a batch. -/
def gather : Batch α where
  ids := b.ids.biUnion (fun i => (w.gate i).ins.image (tag i))
  req k := w.need (top k) k.tail

theorem req (i a : Addr) : (w.gather b).req (tag i a) = w.need i a := by simp [gather]

theorem tag_mem {i a : Addr} (hi : i ∈ b.ids) (ha : a ∈ (w.gate i).ins) :
    tag i a ∈ (w.gather b).ids :=
  mem_biUnion.mpr ⟨i, hi, mem_image_of_mem _ ha⟩

theorem parts {k : Addr} (hk : k ∈ (w.gather b).ids) :
    top k ∈ b.ids ∧ k.tail ∈ (w.gate (top k)).ins ∧ tag (top k) k.tail = k := by
  obtain ⟨i, hi, h⟩ := mem_biUnion.mp hk
  obtain ⟨a, ha, rfl⟩ := mem_image.mp h
  simpa using And.intro hi ha

theorem sum_gather {M : Type} [AddCommMonoid M] (f : Addr → M) :
    ∑ k ∈ (w.gather b).ids, f k =
      ∑ i ∈ b.ids, ∑ a ∈ (w.gate i).ins, f (tag i a) := by
  unfold gather
  dsimp only
  rw [sum_biUnion]
  · exact sum_congr rfl fun _ _ => sum_image (fun _ _ _ _ e => congrArg List.tail e)
  · intro i _ j _ ne
    refine disjoint_left.mpr fun k hi hj => ?_
    obtain ⟨a, _, rfl⟩ := mem_image.mp hi
    obtain ⟨a', _, e⟩ := mem_image.mp hj
    exact ne (by simpa using congrArg top e.symm)

theorem count (n : ℕ) (h : ∀ i ∈ b.ids, (w.gate i).ins.card ≤ n) :
    (w.gather b).ids.card ≤ b.ids.card * n := by
  have e : (w.gather b).ids.card = ∑ i ∈ b.ids, (w.gate i).ins.card := by
    simpa using w.sum_gather b (fun _ => (1 : ℕ))
  rw [e]; simpa using sum_le_sum h

def root (r i : Addr) : Addr := (r.child true).child i
def id (r i a : Addr) : Addr := r.slot (tag i a)

/-- Routing invariant at job `i`, root `r` for addresses. -/
def Linked (r : Addr) (sock : α → Socket) (i : Addr) :=
  Routes (w.gate i) (root r i) (id r i) (b.req i).sock (fun a => sock (w.need i a))

variable {w b} {r : Addr} {sock : α → Socket} (h : ∀ i ∈ b.ids, w.Linked b r sock i)
include h

theorem fresh : FreshWires r ((w.gather b).footprint sock) := by
  refine FreshWires.mapped _ _ fun k hk => ?_
  obtain ⟨hi, _, e⟩ := w.parts b hk
  rw [← e, req]
  exact ((h _ hi).take _).2

theorem outputs : ∑ i ∈ b.ids, (w.gate i).give = b.footprint Job.sock := by
  rw [footprint_sum]; exact sum_congr rfl fun i hi => (h i hi).give

theorem inputs : ∑ i ∈ b.ids, (w.gate i).take = (w.gather b).footprint sock := by
  rw [footprint_sum, sum_gather]
  refine sum_congr rfl fun i hi => ?_
  rw [← Multiset.sum_map_singleton (w.gate i).take, Gate.take, Multiset.map_map]
  change (∑ a ∈ (w.gate i).ins, ({(w.gate i).consumes a} : Multiset Socket)) = _
  exact sum_congr rfl fun a _ => by rw [req, ((h i hi).take a).1]

end

/-- Compose a layout providing for all the upstream requests with this layer. -/
theorem seq {w : ℋ (Layer α)} {b : ℋ (Batch Job)} {r : ℋ Addr} (sock : α → Socket)
    (hs : Small b.ids.card)
    (hw : ∀ i : ℋ Addr, Ev (i ∈ b.ids) → GateValid (w.gate i) ∧ Ev (w.Linked b r sock i))
    {xs : ℋ (Multiset Socket)} {l : ℋ Layout} {d : ℋ ℕ}
    (hl : Line (r.child false) xs ((w.gather b).footprint sock) d l) :
    Line r xs (b.footprint Job.sock) (d+2) (l + w.board b) := by
  have he : Ev (∀ i ∈ b.ids, w.Linked b r sock i) :=
    Ev.forall_iff.mpr fun i => Ev.imp_iff.mpr fun hi => (hw i hi).2
  refine hl.seq ((Line.par hs (fun i hi => (hw i hi).1) ?_).congr ?_ ?_) ?_
  · evt [he]; exact fun i hi => ⟨(he i hi).addr, (he i hi).zone⟩
  · evt [he]; exact inputs he
  · evt [he]; exact outputs he
  · evt [he]; exact Layer.fresh he

end Layer

/-! ## Saturation forest compiler

Dimensions: width `w` for the first grid. Allow `2w+2` jobs at
height N+1; each step to lower height can multiply that by
`Ep.slow 2`. At height 0, need three fresh indices per job in
the second grid (which has width `w'`). So choose `w'` at the
size needed, and `w` so large that still `2w'+1 ≤ w²` (first
grid can feed the second).
-/

namespace Forest
open Batch Far.Grid

def width [Cur] := Ep.slow 4

/-- Capacity at height h. -/
def cap [Cur] (h : ℕ) := (2*width+2) * Ep.slow 2 ^ (N+1-h)

def width' [Cur] := 3 * cap 0 + 1

omit [Epoch] in
theorem width_small : Small width := slow_small 4

theorem cap_small (h : ℕ) : Small (cap h) :=
  Ep.slow_bd 5 (fun f => ((2*f 4+2) * f 2 ^ (N+1-h) : ℕ))

theorem width'_small : Small width' :=
  sm_add (sm_mul (Small.const _) (cap_small 0)) (Small.const _)

omit [Epoch] in
private theorem ample_nat (x y : ℕ) (h : 100*(y+1) ≤ x) :
    2*(3*((2*x+2)*y)+1)+1 ≤ x*x := by nlinarith

theorem ample : Ev (2*width'+1 ≤ width * width) := by
  evt [Ep.le_slow 4 (fun f => 100*(f 2 ^ (N+1)+1))] with h
  exact ample_nat _ _ h

theorem cap_step [Cur] {h : ℕ} (hh : h ≤ N) :
    cap (h+1) * Ep.slow 2 = cap h := by
  unfold cap
  rw [show N+1-h = N+1-(h+1)+1 by omega, pow_succ, mul_assoc]

/-- The sockets consumed by the first grid. These are exactly
the return destinations at the root. -/
def bank [Cur] (r : Addr) : Batch Socket :=
  ⟨ins (Finset.range width), fun a => house (r.slot a) A true⟩

def bankSockets [Cur] (r : Addr) : Multiset Socket := (bank r).footprint id

/-- Test state near seed on cuts; variation almost arbitrary
(Schwartz there). -/
def Trial (r : ℋ Addr) (x v : ℋ Sheet) :=
  ∀ a : ℋ Addr, Ev (a ∈ (bank r).ids) →
    Attains (Stream.input ((bank r).req a)) x v seed (v ((bank r).req a))

/-- Input invariant at a common height. -/
structure Scheduled (h : ℕ) (b : ℋ (Batch Job)) : Prop where
  count : Ev (b.ids.card ≤ cap h)
  ok (i : ℋ Addr) (_ : Ev (i ∈ b.ids)) : OK h (b.req i)

theorem Scheduled.small {h : ℕ} {b : ℋ (Batch Job)} (sb : Scheduled h b) :
    Small b.ids.card :=
  sm_mono (cap_small h) sb.count

/-- Compiler output. -/
structure Production where
  board : Layout
  stream : Addr → Stream

/-- Output invariant. Routing; valid delivery per job (even
in a larger layout); on any trial all jobs hit, according to
a common synchronized variation `d`. -/
structure Success (h : ℕ) (bank root : ℋ Addr) (b : ℋ (Batch Job)) (p : ℋ Production) : Prop where
  line : Line root (bankSockets bank) (b.footprint Job.sock) (5 + 2*h) p.board
  ship {l : ℋ Layout} (_ : Ev (p.board ⊆ l)) (i : ℋ Addr) (_ : Ev (i ∈ b.ids)) :
    Shipped h l (b.req i) (p.stream i)
  hits (x v : ℋ Sheet) (_ : Trial bank x v) :
    ∃ d : ℋ Signal, Schwartz d ∧
      ∀ i : ℋ Addr, Ev (i ∈ b.ids) → Hit h (b.req i) (p.stream i) x v d

abbrev Compiler := Addr → Addr → Batch Job → Production

/-- Compiler correct at given height. -/
def Works (h : ℕ) (c : ℋ Compiler) :=
  ∀ (bank root : ℋ Addr) (b : ℋ (Batch Job)), Scheduled h b →
    Success h bank root b (c bank root b)

/-! ### Inductive step with a loft (topmost saturation layer) -/

def loft (w : Addr → Node) : Layer Job :=
  ⟨fun i => (w i).gate, fun i => (w i).need⟩

/-- Compose with loft. -/
def next (b : Batch Job) (w : Addr → Node) (p : Production) : Production where
  board := p.board + (loft w).board b
  stream i := (w i).run fun a => p.stream (tag i a)

namespace Loft
variable {h : ℕ} {b : ℋ (Batch Job)} {w : ℋ (Addr → Node)} {r : ℋ Addr}
variable (sb : Scheduled (h+1) b)
variable (works : ∀ i : ℋ Addr, Ev (i ∈ b.ids) →
  Node.Works h (Layer.root r i) (Layer.id r i) (b.req i) (w i))
include sb works

/-- Upstream batch satisfies schedule. -/
theorem schedule (hh : h ≤ N) : Scheduled h ((loft w).gather b) where
  count := by
    have lim : Ev (∀ i ∈ b.ids, (w i).gate.ins.card ≤ Ep.slow 2) :=
      Ev.forall_iff.mpr fun i => Ev.imp_iff.mpr fun hi => (works i hi).size
    evt [lim, sb.count] with lim hc
    exact ((loft w).count b _ lim).trans ((Nat.mul_le_mul_right _ hc).trans (cap_step hh).le)
  ok k hk := by
    have hi : Ev (top k ∈ b.ids) := by evt [hk]; exact ((loft w).parts b hk).1
    exact (works _ hi).need k.tail (by evt [hk]; exact ((loft w).parts b hk).2.1)

/-- Output invariant through one step. -/
theorem success {bank : ℋ Addr} {p : ℋ Production}
    (sp : Success h bank (r.child false) ((loft w).gather b) p) :
    Success (h+1) bank r b (next b w p) where
  line := by
    rw [show 5 + 2*(h+1) = (5 + 2*h) + 2 by omega]
    exact Layer.seq (w := loft w) (r := r) Job.sock sb.small
      (fun i hi => ⟨(works i hi).valid, (works i hi).routes⟩) sp.line
  ship {l} hl i hi := by
    have hp : Ev (p.board ⊆ l) := by
      evt [hl]; exact fun _ h => hl (Multiset.mem_add.mpr (.inl h))
    have mem : Ev ((w i).gate ∈ l) := by
      evt [hl, hi]; exact hl (Multiset.mem_add.mpr (.inr ((loft w).mem b hi)))
    refine (works i hi).ship mem (fun a => p.stream (tag i a)) fun a ha => ?_
    exact (sp.ship hp (tag i a) (by evt [hi, ha]; exact (loft w).tag_mem b hi ha)).congr
      (.all ((loft w).req b i a)) (.all rfl)
  hits x v tr := by
    obtain ⟨d, hd, hits⟩ := sp.hits x v tr
    exact ⟨d, hd, fun i hi => (works i hi).hit hd (fun a => p.stream (tag i a)) fun a ha =>
      (hits (tag i a) (by evt [hi, ha]; exact (loft w).tag_mem b hi ha)).congr
        (.all ((loft w).req b i a)) (.all rfl)⟩

end Loft

/-- Compile at tree-root level, assuming height zero compiler. -/
theorem forest [Ladder] (hr : RankOne) (start : ∃ c : ℋ Compiler, Works 0 c) :
    ∃ c : ℋ Compiler, Works (N+1) c := by
  obtain ⟨m, hm⟩ := Mill.exists_good hr
  suffices ∀ h : ℕ, h ≤ N+1 → ∃ c : ℋ Compiler, Works h c from this _ le_rfl
  intro h hh
  induction h with
  | zero => exact start
  | succ h ih =>
    obtain ⟨c, hc⟩ := ih (by omega)
    let ws : ℋ (Addr → Batch Job → Addr → Node) :=
      fun r b i => m h (Layer.root r i) (Layer.id r i) (b.req i)
    refine ⟨fun bank r b =>
        next b (ws r b) (c bank (r.child false) ((loft (ws r b)).gather b)),
      fun bank r b sb => ?_⟩
    have hh : h ≤ N := by omega
    have ok := fun (i : ℋ Addr) hi => hm h hh (Layer.root r i) (Layer.id r i) _ (sb.ok i hi)
    exact Loft.success (w := ws r b) sb ok (hc _ _ _ (Loft.schedule sb ok hh))

/-! ## Closing the circuit -/

/-- Final pump request as in `Request`, with address. -/
structure Order where
  bank : Addr
  socket : Socket
  target : X 3 → ℂ

namespace Order
open scoped Price

def Good (o : ℋ Order) := Valid o.socket o.target

def job (s : Socket) (x : ℝ) (b : Signal) : Job :=
  ⟨.o, x, b, ⟨s, linearTx (Mat.one 3)⟩⟩

def keyOf (a : Addr) := 0 :: a

section
variable [Cur] (o : Order)

/-- Feedback sockets. -/
def sockets := bankSockets o.bank

/-- Tip parameter to hit output price. -/
def premium : ℝ := (o.socket.price - A) / 3^N

def send := job o.socket o.premium (positive o.target)
def returnJob (s : Socket) := job s 0 seed

/-- One final job per feedback socket, plus pump job. -/
def batch : Batch Job where
  ids := insert [] ((Forest.bank o.bank).ids.image keyOf)
  req
    | [] => o.send
    | _ :: a => returnJob ((Forest.bank o.bank).req a)

theorem hub : [] ∈ o.batch.ids := Finset.mem_insert_self ..

theorem returns (i : Addr) (ne : i ≠ []) :
    o.batch.req i = returnJob ((Forest.bank o.bank).req i.tail) := by
  cases i
  · contradiction
  · rfl

theorem count : o.batch.ids.card ≤ cap (N+1) := by
  have h : (Forest.bank o.bank).ids.card ≤ width + width + 1 := by
    simpa [Forest.bank] using card_ins (Finset.range width)
  exact (Finset.card_insert_le ..).trans
    ((Nat.add_le_add_right (Finset.card_image_le.trans h) _).trans
      (by simp only [cap, tsub_self, pow_zero, mul_one]; omega))

theorem footprint : o.batch.footprint Job.sock = o.sockets + {o.socket} := by
  rw [footprint_sum]
  unfold batch
  dsimp only
  rw [Finset.sum_insert (by simp [keyOf]), Finset.sum_image, add_comm]
  · rw [sockets, bankSockets, footprint_sum]; rfl
  · exact fun _ _ _ _ e => congrArg List.tail e

/-- Select job by feedback socket. -/
def idx (s : Socket) := Classical.epsilon fun i =>
  i ∈ o.batch.ids ∧ o.batch.req i = returnJob s

theorem idx_ok {s : Socket} (hs : s ∈ o.sockets) :
    o.idx s ∈ o.batch.ids ∧ o.batch.req (o.idx s) = returnJob s := by
  unfold sockets bankSockets at hs
  obtain ⟨a, ha, rfl⟩ := mem_footprint.mp hs
  exact Classical.epsilon_spec (p := fun i =>
      i ∈ o.batch.ids ∧ o.batch.req i = returnJob ((Forest.bank o.bank).req a))
    ⟨keyOf a, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha), rfl⟩

theorem properties {s : Socket} (hs : s ∈ o.sockets) :
    s.zone = .bank ∧ s.cut ∧ s.thick = false := by
  unfold sockets bankSockets at hs
  obtain ⟨a, _, rfl⟩ := mem_footprint.mp hs
  exact ⟨rfl, rfl, rfl⟩

theorem plug : o.sockets.Nodup ∧ ∀ s ∈ o.sockets, s.id ∈ o.bank.slots ∧ s.Osc := by
  unfold sockets bankSockets
  constructor
  · exact Multiset.Nodup.map
      (fun _ _ e => o.bank.slot_injective (congrArg Socket.id e)) (Forest.bank o.bank).ids.nodup
  · intro s hs
    obtain ⟨a, _, rfl⟩ := mem_footprint.mp hs
    exact ⟨o.bank.slot_mem a, rfl, .inl rfl⟩

open Classical in
/-- Seed on feedback sockets, extended by zero. -/
def initial : Sheet := fun s => if s ∈ o.sockets then seed else 0

open Classical in
/-- Streams produced for feedback sockets, extended by zero. -/
def feed (p : Production) (s : Socket) : Stream :=
  if s ∈ o.sockets then p.stream (o.idx s) else Stream.zero

/-- Machine read off from compiler output. -/
def machine (p : Production) : Machine where
  board := p.board
  seed := o.initial
  loop := Op.pi (o.feed p)
  send := p.stream []
  lag := lag 0 (N+1) .o
  sendLag := lag o.premium (N+1) .o

end

theorem root_rate [Cur] (x : ℝ) : Program.rate x (N+1) .o = A + 3^N*x := by
  simp [Program.rate, tip, extra]

theorem ok {s : ℋ Socket} {x : ℋ ℝ} {b : ℋ Signal} (hb : Schwartz b) (hp : Ev (Pure b))
    (hx : Ev (AllowedTip x)) (hs : Ev (s.zone = .bank ∧ s.price = A + 3^N*x)) :
    OK (N+1) (job s x b) where
  tip := hx
  target := hb
  pure := hp
  fit := unit_one.fit (by
    evt [hs]; change s.zone = .bank ∧ s.price = Program.rate x (N+1) .o; rwa [root_rate])
  warp := .all warp_root.symm
  thick h := by omega

theorem allowed_zero [Ladder] : AllowedTip 0 :=
  ⟨le_rfl, div_nonneg (by unfold maxPrice; price only) (by positivity)⟩

variable {o : ℋ Order}

theorem send_ok [Ladder] (ho : Good o) : OK (N+1) o.send := by
  apply ok (positive_rapid ho.rapid) (.all (positive_pure _))
  · evt [ho.lower, ho.upper, current] with l u c
    change o.socket.price ≤ maxPrice at u
    exact ⟨div_nonneg (by price only [l, c.rate]) (by positivity),
      div_le_div_of_nonneg_right (by price only [c.rate, u]) (by positivity)⟩
  · evt [ho.zone] with z
    exact ⟨z, by rw [premium, mul_div_cancel₀ _ (by positivity)]; ring⟩

/-- Successfully scheduled all jobs. -/
theorem scheduled [Ladder] (ho : Good o) : Scheduled (N+1) o.batch where
  count := .all o.count
  ok i hi := by
    by_cases e : Ev (i = [])
    · exact (send_ok ho).congr (by evt [e]; rw [e]; rfl)
    let s : ℋ Socket := (Forest.bank o.bank).req i.tail
    have h : OK (N+1) (returnJob s) := ok seed_ok.rapid (.all seed_ok.pure)
      (.all allowed_zero) (.all ⟨rfl, by rw [mul_zero, add_zero]; rfl⟩)
    exact h.congr (by evt [Ev.not_iff.mpr e] with ne; exact (o.returns i ne).symm)

private theorem seeded (o : ℋ Order) : SchwartzAll o.initial := by
  intro s
  by_cases hs : Ev (s ∈ o.sockets)
  · exact seed_ok.rapid.congr (by evt [hs]; rw [initial, ite_eq_left hs])
  · exact Schwartz.zero.congr (by evt [Ev.not_iff.mpr hs] with hs; rw [initial, ite_eq_right hs])

theorem trial {x v : ℋ Sheet} (hx : SchwartzAll x) (he : AgreesAll x o.initial)
    (hv : SchwartzAll v) : Trial o.bank x v := by
  intro a ha
  let s : ℋ Socket := (Forest.bank o.bank).req a
  have e : Ev (o.initial s = seed) := by
    evt [ha]
    have hs : s ∈ o.sockets := by
      unfold sockets bankSockets
      exact mem_footprint.mpr ⟨a, ha, rfl⟩
    rw [initial, ite_eq_left hs]
  have m : Models (x s) (o.initial s) := ⟨hx s, seeded o s, he s⟩
  exact ⟨m.congr (.all rfl) e, (hv s).models⟩

/-- Compiler invariant at root. -/
def Fulfilled (o : ℋ Order) (p : ℋ Production) :=
  Success (N+1) o.bank (o.bank.child ()) o.batch p

variable {p : ℋ Production}

namespace Fulfilled
variable (h : Fulfilled o p)
include h

theorem line : Line (o.bank.child ()) o.sockets (o.sockets + {o.socket})
    (5 + 2*(N+1)) p.board :=
  (Success.line h).congr (.all rfl) (.all o.footprint)

theorem active (ho : Good o) : Ev (∀ s, Active p.board s ↔ s ∈ o.sockets) := by
  evt [h.line.build.wiring, h.line.cuts, ho.cut] with hw hc h0
  intro s
  constructor
  · rintro ⟨hg, hs, _⟩
    rcases Multiset.mem_add.mp (hc s hg hs) with h | h
    · exact h
    · rw [Multiset.mem_singleton.mp h, h0] at hs; contradiction
  · intro hs
    obtain ⟨hz, cut, _⟩ := o.properties hs
    refine ⟨?_, cut, hz⟩
    rw [hw.gives]
    exact Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inl hs)))

theorem send : Shipped (N+1) p.board o.send (p.stream []) :=
  Success.ship h (.all fun hg => hg) [] (.all o.hub)

theorem bank (s : ℋ Socket) (hs : Ev (s ∈ o.sockets)) :
    Shipped (N+1) p.board (returnJob s) (o.feed p s) :=
  (Success.ship h (.all fun hg => hg) (o.idx s)
    (by evt [hs]; exact (o.idx_ok hs).1)).congr
    (by evt [hs]; exact (o.idx_ok hs).2) (by evt [hs]; rw [feed, ite_eq_left hs])

theorem feed_ok (s : ℋ Socket) :
    Stream.Tame (o.feed p s) ∧ Stream.Smooth (o.feed p s) := by
  by_cases hs : Ev (s ∈ o.sockets)
  · exact ⟨(h.bank s hs).tame, (h.bank s hs).smooth⟩
  · have e : Ev (Stream.zero = o.feed p s) := by
      evt [Ev.not_iff.mpr hs] with hs; rw [feed, ite_eq_right hs]
    exact ⟨Stream.zero_tame.congr e, Stream.zero_smooth.congr e⟩

/-- Close feedback loops. -/
theorem build [Ladder] : Build .bank o.bank 0 {o.socket} depth p.board := by
  have cut (s : ℋ Socket) (hs : Ev (s ∈ o.sockets)) :=
    (h.bank s hs).trace.guard (by evt [hs]; exact (o.properties hs).2.2)
  apply Build.mono (d := 5 + 2*(N+1))
  · exact Build.plug (h.line.build.ports_congr (.all (add_zero _).symm) (.all rfl))
      (.all o.plug) cut
  · evt []; unfold depth N; price only

omit h in
theorem aim {j : ℋ Job} {u : ℋ Stream} {x v : ℋ Sheet} {d : ℋ Signal}
    (hh : Hit (N+1) j u x v d) : Attains u x v j.target 0 :=
  Attains.congr hh (.all rfl) (.all (by simp [goal])) (.all (by simp [tangent, Program.slope]))

/-- Desired values and zero variations (up to infinitesimals). -/
theorem attainable {x v : ℋ Sheet} (tr : Trial o.bank x v) :
    Attains (p.stream []) x v (positive o.target) 0 ∧
      ∀ s : ℋ Socket, Attains (o.feed p s) x v (o.initial s) 0 := by
  obtain ⟨d, _, hits⟩ := Success.hits h x v tr
  refine ⟨aim (hits [] (.all o.hub)), fun s => ?_⟩
  by_cases hs : Ev (s ∈ o.sockets)
  · apply (aim (hits (o.idx s) (by evt [hs]; exact (o.idx_ok hs).1))).congr
    · evt [hs]; rw [feed, ite_eq_left hs]
    · evt [hs]; rw [(o.idx_ok hs).2, initial, ite_eq_left hs]; rfl
    · exact .all rfl
  · have a : Attains Stream.zero x v 0 0 := ⟨Schwartz.zero.models, Schwartz.zero.models⟩
    exact a.congr (by evt [Ev.not_iff.mpr hs] with hs; rw [feed, ite_eq_right hs])
      (by evt [Ev.not_iff.mpr hs] with hs; rw [initial, ite_eq_right hs]) (.all rfl)

omit h in
theorem self_trial (o : ℋ Order) : Trial o.bank o.initial o.initial :=
  trial (seeded o) (fun s => (seeded o s).models.approx) (seeded o)

theorem loop_pure : Ev (∀ x, PureAll x → PureAll ((o.machine p).loop.f x) ∧
    ∀ v, PureAll v → PureAll ((o.machine p).loop.d x v)) := by
  have h : Ev (∀ s x v, PureAll x → PureAll v →
      Pure ((o.feed p s).f x) ∧ Pure ((o.feed p s).d x v)) :=
    Ev.forall_iff.mpr fun s => (h.feed_ok s).1.pure
  evt [h]
  exact fun x hx => ⟨fun s => (h s x x hx hx).1, fun v hv s => (h s x v hx hv).2⟩

/-- Meet the central machine contract. -/
theorem reliable [Ladder] (ho : Good o) :
    Reliable o.bank o.socket o.target (o.machine p) where
  build := h.build
  returns x hx s hs := by
    have hb : Ev (s ∈ o.sockets) := by
      evt [h.active ho, hs] with ha hs; exact (ha s).mp hs
    exact ((h.bank s hb).delivery x hx).congr
      (.all ⟨rfl, rfl, sends_one _⟩)
  sends x hx := (h.send.delivery x hx).congr (.all ⟨rfl, rfl, sends_one _⟩)
  off := by
    evt [h.active ho] with ha
    intro s hs x
    have ne : s ∉ o.sockets := fun hb => hs ((ha s).mpr hb)
    change (o.feed p s).f x = 0
    rw [feed, ite_eq_right ne]; rfl
  lag := by evt [current] with c; exact lag_nonneg c allowed_zero (N+1) _
  loop_reg j := Op.Regular.pi fun s => (h.feed_ok s).1.reg j
  send_reg := h.send.tame.reg
  loop_pure := h.loop_pure
  send_pure := by evt [h.send.tame.pure] with hp; exact fun x hx => (hp x x hx hx).1
  seed := seeded o
  seed_pure := by
    evt []
    intro s
    change Pure (o.initial s)
    rw [initial]
    split
    · exact seed_ok.pure
    · exact fun _ => rfl
  reset s := by
    simp only [machine, Op.pi]
    exact ((h.attainable (self_trial o)).2 s).base.approx
  aim y hy := by
    have a := (h.attainable (self_trial o)).1.base.approx y hy
    simpa only [Cv, Pi.zero_apply, machine, Pi.sub_apply, positive_pos] using
      tendsto_pi_nhds.mp a .pos
  kills _ _ hx he hv s := by
    simp only [machine, Op.pi, LinearMap.pi_apply]
    exact ((h.attainable (trial hx he hv)).2 s).tangent.approx
  smooth _ _ hx hv s := by
    simp only [machine, Op.pi, LinearMap.pi_apply]
    exact (h.feed_ok s).2 hx hv

end Fulfilled
end Order

def finish [Cur] (c : Compiler) (o : Order) : Machine :=
  o.machine (c o.bank (o.bank.child ()) o.batch)

/-- Blueprint from rank-one synthesis and sync front end. -/
theorem blueprint [Ladder] (hr : RankOne) (start : ∃ c : ℋ Compiler, Works 0 c) :
    ∃ M : ℋ Blueprint, Builds M := by
  obtain ⟨c, h⟩ := forest hr start
  refine ⟨fun r s t => finish c ⟨r, s, t⟩, fun r s t v => ?_⟩
  let o : ℋ Order := ⟨r, s, t⟩
  have ho : Order.Good o := v
  exact Order.Fulfilled.reliable (h _ _ _ (Order.scheduled ho)) ho

end Forest

/-!
## Synchronized front end

Construct the height zero compiler. A keyboard is a grid gate
supplying a docket via assigned grid positions. Then the duet
(first and second grid): along a trial the output jets are given
by a rectangle table, including a usable differential at (0,0)
even if nobody requests that slot. Finally Band adds the
scratch stages, requesting the three rectangle slots at a fresh
index per leg per job, delivering synchronized outputs at all jobs.
-/

namespace Sync
open Forest Far.Grid

abbrev Pair := ℕ × ℕ

def Selects (s : Finset ℕ) (ids : Finset Addr) (sel : Addr → Pair) :=
  Set.MapsTo sel ids (s ×ˢ s : Finset Pair) ∧ Set.InjOn sel ids

/-- Supply one batch of ticket requests by a grid. `sel` chooses
which cell for each ticket. `rack`, `cut` dress grid inputs. -/
structure Keyboard where
  addr : Addr
  indices : Finset ℕ
  meter : Metro
  rack : Addr
  cut : Bool
  b : Batch Ticket
  sel : Addr → Pair

namespace Keyboard
section
omit [Epoch]
variable (w : Keyboard)

def port (i : Addr) := out (w.sel i).1 (w.sel i).2

def idx (p : Addr) := Classical.epsilon fun i => i ∈ w.b.ids ∧ w.port i = p

/-- Grid as `Harp` station recipe, linking just the requested outputs. -/
def harp : Harp where
  addr := w.addr
  indices := w.indices
  meter := w.meter
  id := w.rack.slot
  cut := w.cut
  links := w.b.ids.image w.port
  give p := w.b.req (w.idx p)

/-- Grid input tickets. -/
def feed (t : Tone) : Batch Ticket := ⟨ins w.indices, w.harp.take t⟩

def board [Cur] (t : Tone) : Layout := {w.harp.gate t}

def run [Cur] (t : Tone) (u : Addr → Stream) (i : Addr) :=
  w.harp.render t (w.sel i).1 (w.sel i).2 u

theorem fresh (t : Tone) (hc : w.cut = false) :
    FreshWires w.rack ((w.feed t).footprint Ticket.sock) :=
  FreshWires.mapped _ _ (fun _ _ => ⟨rfl, hc⟩)

variable (hs : Selects w.indices w.b.ids w.sel)
include hs

theorem inj : Set.InjOn w.port w.b.ids :=
  fun _ hi _ hj e => hs.2 hi hj (Prod.ext (out_eq.mp e).1 (out_eq.mp e).2)

theorem links : w.harp.links ⊆ outs w.indices := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hm, hn⟩ := Finset.mem_product.mp (hs.1 hi)
  exact out_mem _ hm hn

omit hs in
theorem idx_ok {p : Addr} (hp : p ∈ w.harp.links) : w.idx p ∈ w.b.ids ∧ w.port (w.idx p) = p :=
  Classical.epsilon_spec (Finset.mem_image.mp hp)

omit hs in
theorem link {i : Addr} (hi : i ∈ w.b.ids) : w.port i ∈ w.harp.links :=
  Finset.mem_image_of_mem _ hi

theorem give {i : Addr} (hi : i ∈ w.b.ids) : w.harp.give (w.port i) = w.b.req i := by
  obtain ⟨hj, e⟩ := w.idx_ok (w.link hi)
  exact congrArg w.b.req (w.inj hs hj hi e)

theorem gives :
    w.harp.links.val.map (fun p => (w.harp.give p).sock) = w.b.footprint Ticket.sock := by
  rw [Batch.footprint_sum, ← Multiset.sum_map_singleton (w.harp.links.val.map _),
    Multiset.map_map]
  change (∑ p ∈ w.b.ids.image w.port, ({(w.harp.give p).sock} : Multiset Socket)) = _
  rw [Finset.sum_image (w.inj hs)]
  exact Finset.sum_congr rfl fun i hi => by rw [w.give hs hi]

end

structure Ready (w : ℋ Keyboard) : Prop where
  legal : Tariff.Legal w.meter.fee
  indices : Ev w.indices.Nonempty
  size : Small w.indices.card
  selects : Ev (Selects w.indices w.b.ids w.sel)
  fit (i : ℋ Addr) (_ : Ev (i ∈ w.b.ids)) : Ticket.Fit (w.b.req i) w.meter.price

end Keyboard

/-- Supply invariant while synchronizing. -/
structure Sound (l : ℋ Layout) (tail : List Template) (t : ℋ Ticket)
    (lag : ℋ ℤ) (u : ℋ Stream) : Prop where
  tame : Stream.Tame u
  preSmooth : Stream.PreSmooth u tail
  fed : Fed l t lag u

namespace Keyboard.Ready
variable {w : ℋ Keyboard} (h : Ready w)
include h

theorem harp : Harp.Ready w.harp where
  legal := h.legal
  indices := h.indices
  size := h.size
  links := by evt [h.selects] with hs; exact w.links hs
  fit p hp := h.fit (w.idx p) (by evt [hp]; exact (w.idx_ok hp).1)

theorem line (t : Tone) :
    Line w.addr ((w.feed t).footprint Ticket.sock) (w.b.footprint Ticket.sock) 1 (w.board t) :=
  (Line.singleton (h.harp.valid t) (.all rfl) (.all rfl)).congr (.all rfl) (by
    evt [h.selects, h.harp.give t] with hs e; exact e.trans (w.gives hs))

theorem ij (i : ℋ Addr) (hi : Ev (i ∈ w.b.ids)) :
    Ev ((w.sel i).1 ∈ w.indices ∧ (w.sel i).2 ∈ w.indices) := by
  evt [hi, h.selects] with hi hs
  exact Finset.mem_product.mp (hs.1 hi)

variable {t : Tone} (ht : UnitMatrix t.A) {u : ℋ (Addr → Stream)}
include ht

theorem sound {l : ℋ Layout} {tail : List Template} (hl : Ev (w.board t ⊆ l))
    (hu : ∀ a : ℋ Addr, Ev (a ∈ (w.feed t).ids) →
      Sound l ((model, t.A) :: tail) ((w.feed t).req a) w.meter.start (u a))
    (i : ℋ Addr) (hi : Ev (i ∈ w.b.ids))
    {dst : ℋ Ticket} (he : Ev (w.b.req i = dst)) (nc : Ev (dst.sock.cut = false)) :
    Sound l tail dst w.meter.finish (w.run t u i) := by
  have tame := fun a ha => (hu a ha).tame
  have ij := h.ij i hi
  refine ⟨h.harp.tame ht ij tame,
    h.harp.preSmooth ht ij tame (fun a ha => (hu a ha).preSmooth), ?_⟩
  refine ((h.harp.delivers ht ij tame ?_ ?_ (fun a ha => (hu a ha).fed)).congr
    ?_ (.all rfl) (.all rfl)).fed nc
  · evt [hl]; exact hl (Multiset.mem_singleton_self _)
  · evt [hi]; exact w.link hi
  · evt [hi, h.selects, he] with hi hs he; exact (w.give hs hi).trans he

theorem attains {x v : ℋ Sheet} {b : ℋ Signal} (d : ℋ (Addr → Signal))
    (hu : ∀ a : ℋ Addr, Ev (a ∈ (w.feed t).ids) → Attains (u a) x v b (d a))
    (i : ℋ Addr) (hi : Ev (i ∈ w.b.ids)) :
    Attains (w.run t u i) x v (t.strike model b)
      (t.table b d (w.sel i).1 (w.sel i).2) :=
  h.harp.attains ht (h.ij i hi) d hu

end Keyboard.Ready

/-! ### The two grids -/

section
omit [Epoch]
variable {α β : Type} [Inhabited β] (s : Finset α) (t : Finset β)

def allocate : α → β :=
  Classical.epsilon fun f => Set.MapsTo f s t ∧ Set.InjOn f s

theorem allocate_ok (h : s.card ≤ t.card) :
    Set.MapsTo (allocate s t) s t ∧ Set.InjOn (allocate s t) s := by
  classical
  obtain ⟨e⟩ : Nonempty (s ↪ t) := Function.Embedding.nonempty_of_card_le (by simpa)
  unfold allocate
  refine Classical.epsilon_spec (p := fun f => Set.MapsTo f s t ∧ Set.InjOn f s)
    ⟨fun a => if h : a ∈ s then (e ⟨a, h⟩).1 else default, ?_, ?_⟩
  · intro a ha
    change a ∈ s at ha; simp [ha]
  · intro a ha b hb hab
    change a ∈ s at ha; change b ∈ s at hb; simp only [ha, hb, dite_eq_left] at hab
    exact congrArg Subtype.val (e.injective (Subtype.ext hab))

end

def minor [Cur] := Finset.range width
def major [Cur] := Finset.range width'

def last : Template := (kit.cub, three.A)
def second : Template := (model, two.A)

/-- Build the two grids for a batch of tickets given selected cells. -/
structure Duet where
  rack : Addr
  r : Addr
  b : Batch Ticket
  sel : Addr → Pair

namespace Duet
section
variable [Cur] (d : Duet)

def secondGrid : Keyboard := ⟨d.r.child true, major, sync 1, d.r, false, d.b, d.sel⟩

def firstGrid : Keyboard :=
  let b := d.secondGrid.feed two
  ⟨d.r.child false, minor, sync 0, d.rack, true, b, allocate b.ids (minor ×ˢ minor)⟩

def board := d.firstGrid.board one + d.secondGrid.board two

def input (a : Addr) := Stream.input ((bank d.rack).req a)
def rows := d.firstGrid.run one d.input
def play := d.secondGrid.run two d.rows

end

structure Ready (d : ℋ Duet) : Prop where
  selects : Ev (Selects major d.b.ids d.sel)
  fit (i : ℋ Addr) (_ : Ev (i ∈ d.b.ids)) : Ticket.Fit (d.b.req i) A

theorem zero_mem [Cur] : 0 ∈ major := Finset.mem_range.mpr (Nat.succ_pos _)

namespace Ready
variable [Ladder] {d : ℋ Duet}

theorem secondGrid (h : Ready d) : Keyboard.Ready d.secondGrid where
  legal := sync_legal 1
  indices := .all ⟨_, zero_mem⟩
  size := by simpa only [Duet.secondGrid, major, Finset.card_range] using width'_small
  selects := h.selects
  fit := h.fit

theorem firstGrid (d : ℋ Duet) : Keyboard.Ready d.firstGrid where
  legal := sync_legal 0
  indices := by
    evt [slow_large 4 0] with h
    exact ⟨0, Finset.mem_range.mpr (by exact_mod_cast h)⟩
  size := by simpa only [Duet.firstGrid, minor, Finset.card_range] using width_small
  selects := by
    evt [ample] with h
    refine allocate_ok _ _ ((card_ins major).trans ?_)
    simpa only [major, minor, Finset.card_product, Finset.card_range, two_mul] using h
  fit _ _ := unit2.fit (.all ⟨rfl, rfl⟩)

theorem line (h : Ready d) :
    Line d.r (bankSockets d.rack) (d.b.footprint Ticket.sock) 3 d.board :=
  Line.seq ((firstGrid d).line one) (h.secondGrid.line two)
    (.all (d.secondGrid.fresh two rfl))

-- Here begins the smoothing triple.

omit [Ladder] in
private theorem input_sound (d : ℋ Duet) (l : ℋ Layout) (a : ℋ Addr) :
    Sound l [(model, one.A), second, last]
      ((d.firstGrid.feed one).req a) 0 (d.input a) where
  tame := Stream.input_tame _
  preSmooth := fun _ _ _ hv =>
    Weaves.smoothing_after kit.smoothing (hv.eval ((bank d.rack).req a))
  fed := by
    constructor
    · intro h
      exact ((by decide : true ≠ false) (Ev.const_iff.mp h)).elim
    · exact fun _ => .all ⟨rfl, fun _ => sends_one _⟩

theorem sound (h : Ready d) {l : ℋ Layout} (hl : Ev (d.board ⊆ l))
    (i : ℋ Addr) (hi : Ev (i ∈ d.b.ids))
    {dst : ℋ Ticket} (he : Ev (d.b.req i = dst)) (nc : Ev (dst.sock.cut = false)) :
    Sound l [last] dst (date 2) (d.play i) := by
  refine h.secondGrid.sound unit2 ?_ ?_ i hi he nc
  · evt [hl]; exact fun _ hg => hl (Multiset.mem_add.mpr (.inr hg))
  · intro a ha
    refine (firstGrid d).sound unit1 ?_ (fun _ _ => input_sound d l _) a ha (.all rfl) (.all rfl)
    evt [hl]; exact fun _ hg => hl (Multiset.mem_add.mpr (.inl hg))

/-- Grid two gives jets ready for the rectangle trick. -/
theorem jets (h : Ready d) {x v : ℋ Sheet} (tr : Trial d.rack x v) :
    ∃ table : ℋ (ℕ → ℕ → Signal), Schwartz (table 0 0) ∧
      Ev (∀ i, table 0 i + table i 0 - table i i = table 0 0) ∧
      ∀ i : ℋ Addr, Ev (i ∈ d.b.ids) →
        Attains (d.play i) x v stage2 (table (d.sel i).1 (d.sel i).2) := by
  let u : ℋ (Addr → Signal) := fun a => v ((bank d.rack).req a)
  let f : ℋ (Addr → Signal) := fun a =>
    one.table seed u (d.firstGrid.sel a).1 (d.firstGrid.sel a).2
  have hf (a : ℋ Addr) (ha : Ev (a ∈ (d.secondGrid.feed two).ids)) :
      Attains (d.rows a) x v stage1 (f a) :=
    (firstGrid d).attains (u := d.input) unit1 u tr a ha
  exact ⟨two.table stage1 f,
    (h.secondGrid.harp.attains unit2 (.all ⟨zero_mem, zero_mem⟩) f hf).tangent.right,
    .all (two.rectangle stage1 f),
    h.secondGrid.attains unit2 f hf⟩

end Ready
end Duet

/-! ### The rectangle trick -/

/-- Build all three sync layers for one batch of jobs. -/
structure Band where
  rack : Addr
  root : Addr
  b : Batch Job

namespace Band
open Batch

/-- The three corners of a rectangle (other than (0,0)). -/
def slot (i : ℕ) (k : Addr) : Pair :=
  if k = [0] then (0, i) else if k = [1] then (i, 0) else (i, i)

omit [Epoch] in
theorem slot_inj {i j : ℕ} (hi : i ≠ 0) (hj : j ≠ 0) {k k' : Addr}
    (hk : k ∈ three.scratch.keys) (hk' : k' ∈ three.scratch.keys) :
    slot i k = slot j k' → i = j ∧ k = k' := by
  simp only [Tone.scratch, Finset.mem_insert, Finset.mem_singleton] at hk hk'
  rcases hk with rfl | rfl | rfl <;> rcases hk' with rfl | rfl | rfl <;>
    simp [slot, hi, hj.symm]

section
variable [Cur] (w : Band)

/-- Star per job: the three scratch rows, one per corner pattern. -/
def star (i : Addr) : Star 3 :=
  ⟨Layer.root w.root i, (sync 2).fee, three.scratch, Layer.id w.root i, (w.b.req i).ticket⟩

def layer : Layer Ticket :=
  ⟨fun i => (w.star i).gate kit.cub, fun i => (w.star i).take⟩

/-- Fresh rectangle index per job and leg. -/
def seat : Addr × Fin 3 → ℕ :=
  allocate (w.b.ids ×ˢ Finset.univ) (major.erase 0)

/-- Use assigned corners in requesting cells from second grid.
See `sel_leaf` below (first decode job and input port; from
input port decode leg and scratch key). -/
def duet : Duet where
  rack := w.rack
  r := w.root.child false
  b := w.layer.gather w.b
  sel p := slot (w.seat (top p, Star.role 3 p.tail)) p.tail.tail

def u (i a : Addr) := w.duet.play (tag i a)

def production : Production where
  board := w.duet.board + w.layer.board w.b
  stream i := (w.star i).render kit.cub (w.u i)

theorem sel_leaf (i k : Addr) (j : Fin 3) :
    w.duet.sel (tag i ((w.star i).shape.leaf k j)) = slot (w.seat (i, j)) k := by
  simp [duet]

theorem membership {i a : Addr} (hi : i ∈ w.b.ids) (ha : a ∈ (w.star i).shape.ins) :
    tag i a ∈ w.duet.b.ids :=
  w.layer.tag_mem w.b hi ha

theorem ticket_eq (i a : Addr) : w.duet.b.req (tag i a) = (w.star i).take a :=
  w.layer.req w.b i a

private theorem represent (p : Addr) (hp : p ∈ w.duet.b.ids) :
    ∃ x ∈ w.b.ids ×ˢ (Finset.univ : Finset (Fin 3)), ∃ k ∈ three.scratch.keys,
      tag x.1 ((w.star x.1).shape.leaf k x.2) = p := by
  obtain ⟨hi, ha, e⟩ := w.layer.parts w.b hp
  obtain ⟨k, hk, j, ej⟩ := (w.star _).shape.mem_ins.mp ha
  exact ⟨(_, j), Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩, k, hk,
    (congrArg (tag _) ej).trans e⟩

/-- Requested corners are good cells, no duplication. -/
theorem selects (hc : w.b.ids.card ≤ cap 0) :
    Selects major w.duet.b.ids w.duet.sel := by
  let D := w.b.ids ×ˢ (Finset.univ : Finset (Fin 3))
  have hc' : D.card ≤ (major.erase 0).card := by
    rw [Finset.card_erase_of_mem Duet.zero_mem]
    simp only [D, Finset.card_product, Finset.card_univ, Fintype.card_fin, major,
      Finset.card_range, width']
    omega
  obtain ⟨hm, hi⟩ : Set.MapsTo w.seat D (major.erase 0) ∧ Set.InjOn w.seat D :=
    allocate_ok _ _ hc'
  constructor
  · intro p hp
    obtain ⟨⟨i, j⟩, hx, k, _, rfl⟩ := w.represent p hp
    have hx := (Finset.mem_erase.mp (hm hx)).2
    rw [sel_leaf, slot]
    split_ifs <;> simpa [Duet.zero_mem] using hx
  · intro p hp q hq e
    obtain ⟨x, hx, k, hk, rfl⟩ := w.represent p hp
    obtain ⟨y, hy, k', hk', rfl⟩ := w.represent q hq
    rw [sel_leaf, sel_leaf] at e
    obtain ⟨es, rfl⟩ := slot_inj (Finset.mem_erase.mp (hm hx)).1
      (Finset.mem_erase.mp (hm hy)).1 hk hk' e
    rw [hi hx hy es]

end

variable [Ladder] (w : ℋ Band) (h : Scheduled 0 w.b)
include h

theorem star_ready (i : ℋ Addr) (hi : Ev (i ∈ w.b.ids)) :
    Star.Ready (w.star i) three.A where
  fit := (h.ok i hi).fit.congr (.all rfl) (.all (rate_zero ..))
  legal := sync_legal 2
  ok := .all (three.ok_scratch unit3)
  light := three.light_scratch

theorem duet_ready : Duet.Ready w.duet where
  selects := by evt [h.count] with c; exact w.selects c
  fit p hp := by
    have hi : Ev (top p ∈ w.b.ids) := by evt [hp]; exact (w.layer.parts w.b hp).1
    exact ((star_ready w h _ hi).input p.tail
      (by evt [hp]; exact (w.layer.parts w.b hp).2.1)).1

theorem line :
    Line w.root (bankSockets w.rack) (w.b.footprint Job.sock) 5 w.production.board := by
  refine Layer.seq (w := w.layer) Ticket.sock h.small ?_ (duet_ready w h).line
  intro i hi
  have hs := star_ready w h i hi
  refine ⟨hs.valid kit.cub_generic, ?_⟩
  evt [hs.give kit.cub_generic] with give
  exact ⟨rfl, rfl, give, fun _ => ⟨rfl, rfl, rfl⟩⟩

theorem ship {l : ℋ Layout} (hl : Ev (w.production.board ⊆ l))
    (i : ℋ Addr) (hi : Ev (i ∈ w.b.ids)) :
    Shipped 0 l (w.b.req i) ((w.star i).render kit.cub (w.u i)) := by
  have sub : Ev (w.duet.board ⊆ l) := by
    evt [hl]; exact fun _ hg => hl (Multiset.mem_add.mpr (.inl hg))
  have mem : Ev ((w.star i).gate kit.cub ∈ l) := by
    evt [hi, hl]; exact hl (Multiset.mem_add.mpr (.inr (w.layer.mem w.b hi)))
  have hu (a : ℋ Addr) (ha : Ev (a ∈ (w.star i).shape.ins)) :
      Sound l [last] ((w.star i).take a) (date 2) (w.u i a) :=
    (duet_ready w h).sound sub (tag i a) (by evt [hi, ha]; exact w.membership hi ha)
      (.all (w.ticket_eq i a)) (.all rfl)
  have ht := fun a ha => (hu a ha).tame
  have r := star_ready w h i hi
  refine ⟨r.tame kit.cub_generic ht, ?_,
    r.delivers kit.cub_generic ht mem (fun a ha => (hu a ha).fed), by simp [Trace]⟩
  have fresh : Stream.PreSmooth ((w.star i).render kit.cub (w.u i)) [] :=
    r.preSmooth kit.cub_generic (.all rfl) ht fun a ha => (hu a ha).preSmooth
  intro x v hx hv
  simpa only [SmoothAfter] using fresh hx hv

/-- Same variation at every job. -/
theorem hits {x v : ℋ Sheet} (tr : Trial w.rack x v) :
    ∃ d : ℋ Signal, Schwartz d ∧
      ∀ i : ℋ Addr, Ev (i ∈ w.b.ids) →
        Hit 0 (w.b.req i) ((w.star i).render kit.cub (w.u i)) x v d := by
  obtain ⟨t, r, e, att⟩ := (duet_ready w h).jets tr
  refine ⟨three.delta kit.cub stage2 (fun _ => t 0 0),
    Tone.schwartz_delta kit.cub_generic.toOk unit3 stage2_ok.rapid (fun _ => r),
    fun i hi => ?_⟩
  have c := (star_ready w h i hi).cast kit.cub_generic
  -- Feed the scratch combination with selected corners of the grid-two table.
  let d : ℋ (Performance.Pool 3 Signal) := fun k j =>
    let p := slot (w.seat (i, j)) k
    t p.1 p.2
  apply Attains.congr (three.scratch_attains kit.cub c.performance
    (.all ⟨rfl, rfl⟩) (b := stage2) d _) (.all rfl)
  · exact .all rfl
  · evt [e]
    simp only [tangent, ite_true]
    congr 1
    funext j
    -- Thus it sees the (0,0) variation at each leg.
    exact e (w.seat (i, j))
  · intro k hk j
    simp only [Station.pool, u]
    have ha := c.input hk j
    refine (att (tag i ((w.star i).shape.leaf k j))
      (by evt [hi, ha]; exact w.membership hi ha)).congr (.all rfl) (.all rfl) ?_
    evt []
    rw [w.sel_leaf]

end Band

theorem Band.success [Ladder] (w : ℋ Band) (h : Scheduled 0 w.b) :
    Success 0 w.rack w.root w.b w.production where
  line := Band.line w h
  ship hl i hi := by
    simp only [production]
    exact Band.ship w h hl i hi
  hits x v tr := by
    simp only [production]
    exact Band.hits w h tr

/-- Height zero compiler. -/
theorem start [Ladder] : ∃ c : ℋ Compiler, Works 0 c :=
  ⟨fun rack r b => Band.production ⟨rack, r, b⟩, fun rack r b h => Band.success ⟨rack, r, b⟩ h⟩

end Sync

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Master
