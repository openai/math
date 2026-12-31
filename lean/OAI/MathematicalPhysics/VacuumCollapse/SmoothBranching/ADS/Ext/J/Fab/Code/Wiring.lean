module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Code.Cabs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Loom.Weave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Chimes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysValid

/-!
# Interface: wiring diagrams for Tanner

Here are the tickets and the format of the hardware that will be
built on request. See ADS on the fabric, in particular the arrangement
of locks, phases and significant parts of the code.

* `Header`: constants available **before** choosing experiments.
* `Ticket`: finite-table request for probes, with replication.
* `Rack`: address formats. Paired ports. Graph checks (with locks).
  Significant subnetworks and copies, in evidence.
* `Wiring`: further data, including a rig. The `shop` assembles the
  catalog, leaving frequency and voice for later.
* `Wiring.Valid`: operational guarantees for laying out campaigns.
  These will be augmented by net and phase guarantees.

All these are at a fixed stage.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Code

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Det ZoomCalc

/-! ## Listing a square-free word -/

/-- Signed legs in order. -/
abbrev Stave (N : ℕ) (A : Type) := Quire N → ℤˣ × A

namespace Stave

variable {N : ℕ} {A : Type} (l : Stave N A)

def word : Word A :=
  ∑ i, Finsupp.single (l i).2 (l i).1.val

def Simple : Prop := Function.Injective (fun i => (l i).2)

theorem dot {B : Type} [AddCommGroup B] (f : A → B) :
    l.word.dot f = ∑ i, (l i).1.val • f (l i).2 := by
  rw [word, ← Word.eval_apply, map_sum]
  simp only [Word.eval_apply, Word.single_dot]

theorem out {a : A} (ha : ∀ i, (l i).2 ≠ a) : l.word a = 0 := by
  classical
  simp only [word, Finsupp.finsetSum_apply, Finsupp.single_apply, ha, ↓reduceIte,
    Finset.sum_const_zero]

theorem word_snoc (x : ℤˣ × A) :
    word (snoc l x) = l.word + Finsupp.single x.2 x.1.val := by
  rw [word, sum_tail]
  simp only [snoc_old, snoc_last, word]

variable {l}

theorem Simple.entry (h : l.Simple) (i) : l.word (l i).2 = (l i).1.val := by
  classical
  rw [word, Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact Finsupp.single_eq_same
  · exact fun _ _ hj => Finsupp.single_eq_of_ne (Ne.symm (fun he => hj (h he)))

theorem Simple.mem (h : l.Simple) {a : A} :
    a ∈ l.word.support ↔ ∃ i, (l i).2 = a := by
  rw [Finsupp.mem_support_iff]
  refine ⟨fun hn => ?_, ?_⟩
  · by_contra! ha
    exact hn (l.out ha)
  · rintro ⟨i,rfl⟩
    rw [h.entry]
    exact Units.ne_zero _

end Stave

/-! ## The request -/

variable [Zoom] [Request] [Design] [Forecast] (s : Stage)

/-- Fixed hardware and spatial charge. Later, `tag` multiples
of the charge can be requested in the position frame of an experiment. -/
structure Header where
  deck : Deck s
  q : K

structure Header.Valid {s : Stage} (h : Header s) : Prop where
  pos : 0 < h.q
  small : Shadows (h.q / s.n) 0
  price : ExactPrice 0 (h.q / s.n)

abbrev Pin := Fin (s.m.v 230.091)

def venue (i : Pin s) : ℝ :=
  0.46 + 0.08 * i.val / s.v 230.091

def station (i : Pin s) : K :=
  K.real (venue s i)

variable {s}

/-- A request for batches of experiments.

Each batch specifies a probe length via its layer, a tone for that probe,
a tag for its buddy, and a position on the normalized belt. There are thirty
experiments per batch for a Latin square and three amplitude variants.

We can ask for wider cloning across batches. This external relation
applies only to the probes (and their bonds).
-/
structure Ticket (_h : Header s) where
  Batch : Tablet
  layer : Batch → Layer s
  tone : Batch → Beat
  tag : Batch → Pin s
  place : Batch → Pin s
  clone : Batch → Batch → Prop

variable {h : Header s}

namespace Ticket

variable (t : Ticket h)

abbrev Ex := t.Batch × Line × Fin 3

structure Valid : Prop where
  layer : Lifts t.layer
  tone : Lifts t.tone
  tag : Lifts t.tag
  place : Lifts t.place
  size : Price (-s.ny (s.v 230.23)) (tabCard t.Batch)
  need (a) : s.Need (t.layer a) (t.tone a)
  symm {a b} : t.clone a b → t.clone b a
  copy {a b} : t.clone a b → t.layer a = t.layer b ∧ t.tone a = t.tone b

end Ticket

/-! ## Address formats -/

/-- Extra index sets. `bin` is cheap (cardinality price zero)
and indexes the significant part of the dyadic code for each probe.
It is the only one used in replication. -/
structure Rack (_t : Ticket h) where
  bin : Tablet
  rest : Tablet
  idle : Tablet

variable {t : Ticket h}

namespace Rack

variable (r : Rack t)

abbrev Slot := Option r.bin
abbrev Pair := t.Ex × r.Slot ⊕ r.rest
abbrev Port := r.Pair × Bool
abbrev Check := t.Ex × r.bin ⊕ r.idle

abbrev Lock := r.Check × Fin h.deck.v
abbrev Wave := r.Pair × Panel s ⊕ r.Check × h.deck.Patch

/-- Replicated pair address; the first contains the probe. -/
abbrev lit (x : t.Ex) (k : r.Slot) : r.Pair := .inl (x,k)
abbrev pod (x : t.Ex) := r.lit x none

/-- Replicated check address. -/
abbrev row (x : t.Ex) (k : r.bin) : r.Check := .inl (x,k)

abbrev arm (p : r.Pair) (a : Panel s) : r.Wave := .inl (p,a)

abbrev wire (e : r.Check) (a : h.deck.Patch) : r.Wave := .inr (e,a)

def cab : r.Pair → Cab s
  | .inl (x,none) => some (t.layer x.1)
  | _ => none

def weight : r.Wave → Weight
  | .inl _ => .tanPort
  | .inr _ => .tanNode

def bond : r.Wave → r.Wave
  | .inl (p,k,a) => r.arm p (k,!a)
  | .inr (e,k,a) => r.wire e (k,!a)

def first : r.Wave → Bool
  | .inl (_,_,a) => !a
  | .inr (_,_,a) => !a

/-! ### Port words and vertex words -/

abbrev LegOf (u : r.Port) := Quire ((r.cab u.1).n u.2)

def leg (u : r.Port) (i : r.LegOf u) :=
  r.arm u.1 ((r.cab u.1).seat u.2 i)

def portList (u : r.Port) : Stave ((r.cab u.1).n u.2) r.Wave :=
  fun i => (markSign i, r.leg u i)

def port (u : r.Port) : Word r.Wave :=
  (r.portList u).word

abbrev probe (x : t.Ex) := r.port (r.pod x, false)

abbrev dummy (x : t.Ex) := r.port (r.pod x, true)

theorem port_simple (u : r.Port) : (r.portList u).Simple :=
  fun _ _ e => (r.cab u.1).seat_injective u.2 (congrArg Prod.snd (Sum.inl.inj e))

def lamp (l : r.Lock) (i : Keys s) :=
  r.wire l.1 (h.deck.lamp l.2 i)

def core (l : r.Lock) : Stave (Ha s) r.Wave :=
  fun i => (h.deck.sign l.2 i, r.lamp l i)

theorem core_simple (l : r.Lock) : (r.core l).Simple :=
  fun _ _ e => h.deck.injective l.2 (congrArg Prod.snd (Sum.inr.inj e))

abbrev Edge := ℤˣ × r.Pair × Panel s

def tailLetter (a : r.Edge) : ℤˣ × r.Wave := (a.1, .inl a.2)

def full (l : r.Lock) (a : r.Edge) : Stave (Ha s + 1) r.Wave :=
  snoc (r.core l) (r.tailLetter a)

theorem full_simple (l : r.Lock) (a : r.Edge) : (r.full l a).Simple := by
  have eq : (fun i => (r.full l a i).2) =
      snoc (fun i => (r.core l i).2) (r.tailLetter a).2 := by
    funext i
    cases i using tailCases
    · rw [full, snoc_old, snoc_old]
    · rw [full, snoc_last, snoc_last]
  rw [Stave.Simple, eq]
  exact snoc_injective (r.core_simple l) (fun _ e => by contradiction)

def tailWord (a : Option r.Edge) : Word r.Wave :=
  match a with
  | none => 0
  | some a => Finsupp.single (.inl a.2) a.1.val

def vertex (edge : r.Lock → Option r.Edge) (l : r.Lock) : Word r.Wave :=
  (r.core l).word + r.tailWord (edge l)

/-! ### Replication

* A significant part of the probe code is matched across experiments
  in the same batch. This includes entire locks.
* For probes themselves, the matching extends to experiments in
  clone batches.
-/

def twin (x y : t.Ex) (k : r.Slot) : Prop :=
  x.1 = y.1 ∨ (k = none ∧ t.clone x.1 y.1)

/-- Copy relation used in weaving. It covers significant lock
cores and the light part (primary port and bonds) of significant
pairs. -/
inductive Copy : r.Wave → r.Wave → Prop
  | arm {x y : t.Ex} {k : r.Slot} {a : Panel s} :
      r.twin x y k → (r.cab (r.lit x k)).light a = true →
      Copy (r.arm (r.lit x k) a) (r.arm (r.lit y k) a)
  | wire {x y : t.Ex} (k : r.bin) (a : h.deck.Patch) :
      x.1 = y.1 → Copy (r.wire (r.row x k) a) (r.wire (r.row y k) a)

theorem twin_layer (ht : t.Valid) {x y : t.Ex} {k} (e : r.twin x y k) :
    t.layer x.1 = t.layer y.1 ∧ t.tone x.1 = t.tone y.1 := by
  rcases e with e | e
  · rw [e]; exact ⟨rfl,rfl⟩
  · exact ht.copy e.2

theorem twin_cab (ht : t.Valid) {x y : t.Ex} {k} (e : r.twin x y k) :
    r.cab (r.lit x k) = r.cab (r.lit y k) := by
  cases k
  · exact congrArg some (r.twin_layer ht e).1
  · rfl

/-- Slot-only edge description. For significant locks this lets us
describe the boundary by batch. -/
abbrev Lug := ℤˣ × r.Slot × Panel s

def attach (x : t.Ex) (l : r.Lug) : r.Edge :=
  (l.1, r.lit x l.2.1, l.2.2)

end Rack

/-! ## Wiring data -/

structure Wiring (t : Ticket h) extends Rack t where
  edge : toRack.Lock → Option toRack.Edge
  lug : t.Batch × bin × Fin h.deck.v → Option toRack.Lug
  pairPos : toRack.Pair → K
  checkPos : toRack.Check → K
  amp : toRack.Wave → K
  rig : Rig toRack.Wave
  target : rig.Bay → Freq
  bucket : toRack.Wave → Zed
  priority : rig.Bay → Bool
  color : toRack.Wave → Option toRack.Wave
  copyBay : rig.Bay → rig.Bay → Prop

namespace Wiring

variable (w : Wiring t)

abbrev lock := w.vertex w.edge

def pos : w.Wave → K
  | .inl (p,_) => w.pairPos p
  | .inr (e,_) => w.checkPos e

/-- Position of a probe's pod. -/
abbrev site (x : t.Ex) := w.pairPos (w.pod x)

/-- Frequency and voice are placeholders. -/
def shop : Shop where
  Wave := Tablet.of w.Wave
  Lock := Tablet.of w.Lock
  Probe := Tablet.of t.Ex
  freq := 0
  voice := 0
  weight := w.weight
  bond := w.bond
  lock := w.lock
  probe := w.probe
  lockTeam := fun _ => .tanner
  layer := fun x => (t.layer x.1).val
  tone := fun x => t.tone x.1
  amp := w.amp
  rig := w.rig
  target := w.target
  crew := .tanner
  first := w.first
  bucket := w.bucket

def weave : Loom.Weave w.shop where
  pos := w.pos
  copy := w.Copy
  copyBay := w.copyBay
  priority := w.priority
  color := w.color

theorem lock_short {l} (hl : w.edge l = none) :
    w.lock l = (w.core l).word := by
  rw [lock, Rack.vertex, hl, Rack.tailWord, add_zero]

theorem lock_long {l a} (hl : w.edge l = some a) :
    w.lock l = (w.full l a).word := by
  rw [lock, Rack.vertex, hl, Rack.full, Stave.word_snoc]
  rfl

/-! ## Design guarantees -/

/-- Placement and replicas. -/
structure Scene : Prop where
  lifts_edge : Lifts w.edge
  lifts_lug : Lifts w.lug
  lifts_pair : Lifts w.pairPos
  lifts_check : Lifts w.checkPos
  cheap : Price 0 (tabCard w.bin)
  location (i) : |w.pos i / mon (-s.belt) - 0.5| ≤ 0.048
  neighbor {l a} : w.edge l = some a →
    Shadows (w.pairPos a.2.1 - w.checkPos l.1) 0

  venue (x) : Price (s.ny (s.v 230.206))
    (w.site x / mon (-s.belt) - station s (t.place x.1))
  lit (x k) : w.pairPos (w.lit x k) = w.site x
  row (x k) : w.checkPos (w.row x k) = w.site x

  far {x y} : x ≠ y → Low (-s.ny 10) (w.site x - w.site y)
  apart {x y a b} : w.weave.Close (w.arm (w.pod x) a) (w.arm (w.pod y) b) → x = y
  fixed (i) :
    w.color i = none ↔ ∃ x a, i = w.arm (w.pod x) a

  lug (x k v) :
    w.edge (w.row x k, v) = (w.lug (x.1,k,v)).map (w.attach x)
  head {x k v l} : w.lug (x.1,k,v) = some l →
    ∃ i, l.2.2 = (w.cab (w.lit x l.2.1)).seat false i

/-- Guarantees about the tuners and projection `rig.project`.
This projection adjusts the pivots only. -/
structure Console : Prop where
  /-- There is an early bay for each port, pivoting at leg 0. -/
  early (u) : ∃ j, w.rig.demand j = w.port u ∧ w.rig.pivot j = w.leg u (.inl 0) ∧
    w.rig.early j = true
  ports (j) : w.rig.early j = true → ∃ u,
    w.rig.demand j = w.port u ∧ w.rig.pivot j = w.leg u (.inl 0) ∧
    ∀ k, w.rig.tuner j k ∈ Set.range (w.leg u)
  lamps (j) : w.rig.early j = false → ∃ l i,
    w.rig.pivot j = w.lamp l (.inl i) ∧ ∀ k, w.rig.tuner j k ∈ Set.range (w.lamp l)

  null_iff {A : Type} [AddCommGroup A] (f : w.Wave → A) :
    w.rig.readout f = 0 ↔ (∀ u, (w.port u).dot f = 0) ∧ (∀ l, (w.lock l).dot f = 0)
  project_small (f : w.Wave → ℝ) (e : ℝ) :
    0 ≤ e → (∀ u, (w.port u).dot f = 0) → (∀ l, |(w.lock l).dot f| ≤ e) →
    ∀ i, |w.rig.project f i - f i| ≤ h.deck.v * e

/-- Charge totals on words, for any solution of the prescribed
rig demands in toric coordinates. -/
structure Totals (f : w.Wave → Coord) : Prop where
  lock (l) : (w.lock l).dot f = 0
  probe (x) : (w.probe x).dot f = (s.frame.lab (s.sound (t.tone x.1),0)).1
  tiny (x) : ((w.probe x).dot f).q = 0 ∧ Price (s.fy 0.2) ((w.probe x).dot f).b
  buddy (x) : ((w.dummy x).dot f).site (w.site x) =
    (0, (t.tag x.1).val * h.q)
  port (u) :
    let z := ((w.port u).dot f).site (w.pairPos u.1)
    Shadows (z.b / s.n) 0 ∧ Shadows (z.q / s.n) 0

/-- Amplitude-squared multiplier for the three variants:
primary, scaled, tilted. -/
def factor (v : Fin 3) (mark : Bool) : K :=
  if v = 1 ∨ (v = 2 ∧ mark = true) then 4 else 1

/-- Imbalance of inverse power. -/
def test (x : t.Ex) : K :=
  (w.probe x).dot (fun i => s.mouth / w.shop.power i)

/-- Power pattern for Latin matching and tag experiments. -/
structure Levels : Prop where
  pattern :
    ∃ base : Layer s → ℤˣ → K, ∀ x : t.Ex, ∀ i : w.LegOf (w.pod x, false),
      w.shop.power (w.leg (w.pod x, false) i) =
        base (t.layer x.1) (markSign i) * factor x.2.2 (decide (i = Quire.last))
  balance (x : t.Ex) : x.2.2 ≠ 2 → w.test x = 0
  tilt (x : t.Ex) : x.2.2 = 2 → Low (s.ny 5) (w.test x)

structure Valid : Prop where
  wired : w.shop.Wired s
  structural : w.shop.Structural s
  priced : w.shop.Priced s
  weave : w.weave.Valid s
  scene : w.Scene
  console : w.Console
  levels : w.Levels
  totals (f : w.Wave → Coord) :
    (∀ j, w.rig.readout f j = Loom.targetLab w.shop s j) → w.Totals f

/-! ### Some conveniences -/

variable {w}

namespace Valid

variable (hw : w.Valid)
include hw

theorem rig : w.rig.Valid (depth s) := hw.wired.rig

theorem project_arm {A : Type} [AddCommGroup A] (f : w.Wave → A)
    (h : ∀ u, (w.port u).dot f = 0) (p a) :
    w.rig.project f (w.arm p a) = f (w.arm p a) := by
  rw [hw.rig.project_eq, Pi.sub_apply]
  by_cases hi : w.arm p a ∈ Set.range w.rig.pivot
  · obtain ⟨j,hj⟩ := hi
    rw [← hj, hw.rig.post_pivot]
    cases he : w.rig.early j
    · obtain ⟨_,_,el,_⟩ := hw.console.lamps _ he
      rw [el] at hj
      contradiction
    · obtain ⟨u,eu,_⟩ := hw.console.ports _ he
      rw [Rig.readout, eu, h u, sub_zero]
  · rw [w.rig.post_out _ hi, sub_zero]

theorem pivot_wire {k a j} (hj : w.rig.pivot j = w.wire k a) :
    (∃ i, h.deck.hue a.1 = .inl i) ∧ a.2 = false := by
  cases he : w.rig.early j
  · obtain ⟨l,i,el,_⟩ := hw.console.lamps _ he
    rw [el] at hj
    have ha := congrArg Prod.snd (Sum.inr.inj hj)
    change _ = a at ha
    rw [← ha]
    exact ⟨⟨i,h.deck.hue_lamp ..⟩,h.deck.principal ..⟩
  · obtain ⟨_,_,el,_⟩ := hw.console.ports _ he
    rw [el] at hj
    contradiction

theorem free_arm (p a) :
    Loom.Free w.shop (w.arm p a) ↔ ∀ b, a ≠ (w.cab p).seat b (.inl 0) := by
  constructor
  · rintro hf b rfl
    obtain ⟨j,_,hj,_⟩ := hw.console.early (p,b)
    exact hf ⟨j,hj⟩
  · rintro hn ⟨j,hj⟩
    change w.rig.pivot _ = _ at hj
    cases he : w.rig.early j
    · obtain ⟨_,_,el,_⟩ := hw.console.lamps _ he
      rw [el] at hj
      contradiction
    · obtain ⟨⟨q,b⟩,_,el,_⟩ := hw.console.ports _ he
      rw [el] at hj
      cases Sum.inl.inj hj
      exact hn b rfl

theorem lock_near {l i} (hi : i ∈ (w.lock l).support) :
    Shadows (w.pos i - w.checkPos l.1) 0 := by
  have aux (j : Keys s) :
      Shadows (w.pos (w.core l j).2 - w.checkPos l.1) 0 := by
    change Shadows (w.checkPos l.1 - _) _
    rw [sub_self]; exact .zero
  cases he : w.edge l
  · rw [w.lock_short he] at hi
    obtain ⟨_,rfl⟩ := (w.core_simple l).mem.mp hi
    exact aux _
  · rw [w.lock_long he] at hi
    obtain ⟨j,rfl⟩ := (w.full_simple ..).mem.mp hi
    cases j using tailCases
    · rw [Rack.full, snoc_old]; exact aux _
    · rw [Rack.full, snoc_last]; exact hw.scene.neighbor he

end Valid

theorem probe_here {x i} (hi : i ∈ (w.probe x).support) :
    w.pos i = w.site x := by
  obtain ⟨_,rfl⟩ := (w.port_simple _).mem.mp hi
  rfl

end Wiring

/-! ### Cab coding for lifted tables -/

theorem Rack.cab_lifts (r : Rack t) (ht : t.Valid) : Lifts r.cab := by
  refine .sum_cases ?_ (.const none)
  have pred : Lifts (fun x : t.Ex × r.Slot => x.2 = none) :=
    LiftsOn.eq (.snd .id) (.const none)
  refine pred.split ?_ ?_
  · refine (ht.layer.comp (.fst (.fst .id)) (Set.mapsTo_univ ..)).opt_some.congr ?_
    rintro ⟨_,k⟩ hk
    have : k = none := hk.2
    subst k
    rfl
  · refine (LiftsOn.const none).congr ?_
    rintro ⟨_,_|_⟩ hk
    · exact (hk.2 rfl).elim
    · rfl

variable (s)

theorem pin_pos : 0 < s.v 230.091 := by eprice []

theorem venue_inj : Function.Injective (venue s) := by
  intro i j e
  simp only [venue, add_right_inj, div_left_inj' (pin_pos s).ne',
    mul_right_inj' (show (0.08 : ℝ) ≠ 0 by norm_num), Nat.cast_inj] at e
  exact Fin.ext e

theorem venue_range (i : Pin s) : venue s i ∈ Set.Icc 0.46 0.54 := by
  have := pin_pos s
  unfold venue
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  have : (i.val : ℝ) < s.v 230.091 := Nat.cast_lt.mpr i.isLt
  rw [← le_sub_iff_add_le', div_le_iff₀ (pin_pos s)]
  linarith only [this]

theorem station_separated {i j} (h : i ≠ j) :
    ExactPrice 0 (station s i - station s j) := by
  rw [station, station, ← map_sub]
  exact .real (sub_ne_zero.mpr ((venue_inj s).ne h))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Code
