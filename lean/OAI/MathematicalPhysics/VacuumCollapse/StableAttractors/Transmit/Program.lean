module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.Cell
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitPolygon
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit.MetricCv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInstalledSeat
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondFoundryDistrict
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClocks
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLayout
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTransmitScales
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog

/-!
# Transmission programs

A wire will consist of many cells, with cuts, matrix products and
tuning information. In this file:

* concatenation and indexing;
* specifications and compactness (including the local fixed-cell-size
  view of a slot);
* restoration after polygon perturbations.

`Planner` constructs ideal programs; `Prep` relates their invariants
to geometric specifications of the wires and proves restoration works.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Cache
open Ep Filter Topology

/-! ## Concatenation indexing

Concatenate arrays of lengths `f i`, using slots `0 ≤ i < m`.
-/

def shiftBy (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, f j

section indexing

variable {f : ℕ → ℕ}

@[simp] theorem shiftBy_zero : shiftBy f 0 = 0 := by simp [shiftBy]

theorem shiftBy_succ (i : ℕ) : shiftBy f (i+1) = shiftBy f i + f i :=
  Finset.sum_range_succ _ _

theorem shiftBy_mono : Monotone (shiftBy f) :=
  monotone_nat_of_le_succ fun i => by rw [shiftBy_succ]; omega

theorem shiftBy_fits {i m j : ℕ} (hi : i < m) (hj : j < f i) :
    shiftBy f i + j < shiftBy f m := by
  exact lt_of_lt_of_le (by rw [shiftBy_succ]; omega) (shiftBy_mono hi)

theorem shiftBy_exists {k m : ℕ} (hk : k < shiftBy f m) :
    ∃ i < m, ∃ j : Fin (f i), k = shiftBy f i + j := by
  induction m with
  | zero => simp at hk
  | succ m ih =>
    by_cases h : k < shiftBy f m
    · obtain ⟨i, hi, eqn⟩ := ih h
      exact ⟨i, Nat.lt_succ_of_lt hi, eqn⟩
    · rw [shiftBy_succ] at hk
      exact ⟨m, Nat.lt_succ_self m, ⟨k - shiftBy f m, by omega⟩, by simp; omega⟩

variable {A : Type*}

/-- Index of a leg within one slot to index in concatenated array. -/
def flatIndex (f : ℕ → ℕ) (p : Σ i : ℕ, Fin (f i)) : ℕ :=
  shiftBy f p.1 + p.2

theorem flatIndex_inj : Function.Injective (flatIndex f) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  change shiftBy f i + j = shiftBy f i' + j' at h
  rcases lt_trichotomy i i' with lt | rfl | lt
  · have := shiftBy_fits lt j.isLt
    omega
  · exact congrArg _ (Fin.ext (Nat.add_left_cancel h))
  · have := shiftBy_fits lt j'.isLt
    omega

/-- Concatenate leg-indexed arrays; constant value out of range. -/
def chain (f : ℕ → ℕ) (m : ℕ) (w : (i : ℕ) → Fin (f i) → A)
    (tip : A) (k : ℕ) : A :=
  if k < shiftBy f m then
    Function.extend (flatIndex f) (fun p => w p.1 p.2) (fun _ => tip) k
  else tip

variable {m : ℕ}

theorem chain_last (w : (i : ℕ) → Fin (f i) → A) (tip : A)
    {k : ℕ} (hk : shiftBy f m ≤ k) : chain f m w tip k = tip :=
  ite_eq_right hk.not_gt

theorem chain_at (w : (i : ℕ) → Fin (f i) → A) (tip : A)
    {i} (hi : i < m) (j : Fin (f i)) :
    chain f m w tip (shiftBy f i + j) = w i j := by
  rw [chain, ite_eq_left (shiftBy_fits hi j.isLt)]
  exact flatIndex_inj.extend_apply (g := fun p => w p.1 p.2) (fun _ => tip) ⟨i, j⟩

/-- Stitch arrays on closed subintervals. -/
def stitch (f : ℕ → ℕ) (m : ℕ) (seam : ℕ → A) (w : (i : ℕ) → Fin (f i + 1) → A) :
    ℕ → A :=
  chain f m (fun i j => w i j.castSucc) (seam m)

variable {seam : ℕ → A} {w : (i : ℕ) → Fin (f i + 1) → A}
  (hw : ∀ i < m, 0 < f i ∧ w i 0 = seam i ∧ w i (Fin.last _) = seam (i+1))
include hw

theorem stitch_seam {i : ℕ} (hi : i ≤ m) :
    stitch f m seam w (shiftBy f i) = seam i := by
  rcases hi.eq_or_lt with e | h
  · subst i; exact chain_last _ _ le_rfl
  · let j : Fin (f i) := ⟨0, (hw i h).1⟩
    exact (chain_at (fun i j => w i j.castSucc) (seam m) h j).trans (hw i h).2.1

theorem stitch_at {i : ℕ} (hi : i < m) (j : Fin (f i + 1)) :
    stitch f m seam w (shiftBy f i + j) = w i j := by
  refine Fin.lastCases ?_ (fun j => chain_at _ _ hi j) j
  rw [Fin.val_last, ← shiftBy_succ, stitch_seam hw hi]
  exact (hw i hi).2.2.symm

end indexing

/-! ## Target conventions and geometric inputs -/

variable [Epoch]

section
variable [Cur]

/-- Gate mark, before any rotation adjustment. -/
def gate (p : Port) : Endpt :=
  ((gateTime, (seat p.gate).frame (optic.label p), 0),
    (seat p.gate).center (optic.label p))

/-- Right end, still at epoch zero. -/
def door (p : Port) : Endpt :=
  (gate (board.dst p)).spun (optic.tx p).R

/-- Exit, at the correct epoch. -/
def dest (p : Port) : Endpt :=
  (door p).shift (mark (board.shift p))

/-- Change of exit labels due to rotation. -/
def shade (p : Port) : Mat 3 :=
  onScreen (optic.tx p).R.tp

def matrixGoal (p : Port) : Mat 3 :=
  (shade p).mm (optic.tx p).A

/-- Finite set of sending ports. -/
def outlets : Finset Port :=
  Classical.epsilon fun s => ∀ p, p ∈ s ↔ board.IsWire p

structure GateReady (p : Port) : Prop where
  has : board.HasPort p
  time : (seat p.gate).x 0 = gateTime
  raw : (gate p).Raw stationI

end

structure Access (p : ℋ Port) : Prop where
  ready : Ev (GateReady p)
  ripe : ∃ e : Endpt, Cv (gate p) e ∧ e.Ripe flatI district

def Repeating (G : Met) : Prop :=
  ∀ k, Function.Periodic G (X.cons (mark k) 0)

/-- Data for an active wire. -/
structure Active (p : ℋ Port) : Prop where
  isWire : Ev (board.IsWire p)
  left : Access p
  right : Access (board.dst p)
  ok : Ev (optic.tx p).Ok
  linear : K.Bd 0 (optic.tx p).A
  inverse : K.Bd 0 (optic.tx p).A.inv
  offset : K.Bd 0 (optic.tx p).d
  delay : Ev (Ep.delay (board.shift p) ∈ Set.Icc 1 (2.05 * b))

/-- Geometric backdrop for transmission. -/
class TxBase : Prop where
  ground : Ground flatI district maxSpan
  periodic : Ev (Repeating stationI)
  repeating : Repeating flatI
  periodic_district (k) : district.Periodic (mark k)
  climate : MetricCv stationI flatI
  outlets_card : K.Bd 0 (fun [_] => (outlets.card : ℝ))
  active {p : ℋ Port} : Ev (board.IsWire p) → Active p

/-! ## Program: cells with indexing information -/

structure Packet where
  n : ℕ
  cell : Cell txJ n
deriving Inhabited

/-- A program of cells. Slot `i` (0-indexed) begins at epoch `i`.
The seam keeps endpoint data in absolute times, and `prod` the cumulative
target product. -/
structure Program where
  count : ℕ
  seam : ℕ → Endpt
  prod : ℕ → Mat 3
  slot : ℕ → Packet
deriving Inhabited

/-- Size of a slot. -/
def Program.extent (q : Program) (i : ℕ) : ℕ := (q.slot i).n

namespace Program

variable (q : Program)

def off (i : ℕ) : ℕ := shiftBy q.extent i

/-- Total number of legs. -/
def size : ℕ := q.off q.count

/-- Flatten leg data generated by the slots. -/
def flatten {A : Type*} (f : {n : ℕ} → ℕ → Cell txJ n → Fin n → A) (d : A) : ℕ → A :=
  chain q.extent q.count (fun i => f i (q.slot i).cell) d

/-- The wire made of these slots. -/
def wire [Cur] : Wire :=
  ⟨q.size, q.flatten (fun i c j => (c.leg stationI j).shift (mark i)) default⟩

def edit (seam : ℕ → Endpt)
    (f : {n : ℕ} → ℕ → Cell txJ n → Cell txJ n) : Program where
  count := q.count
  seam := seam
  prod := q.prod
  slot i := ⟨(q.slot i).n, f i (q.slot i).cell⟩

/-- Access to a cell, for reasoning in fixed dimensions. -/
structure At (i : ℕ) {n : ℕ} (c : Cell txJ n) : Prop where
  lt : i < q.count
  slot : q.slot i = ⟨n, c⟩

variable {q} {i n : ℕ} {c : Cell txJ n}

theorem here (hi : i < q.count) : q.At i (q.slot i).cell := ⟨hi, rfl⟩

namespace At
variable (h : q.At i c)
include h

theorem extent : q.extent i = n := congrArg Packet.n h.slot

/-- Case induction for at-slot statements. -/
@[elab_as_elim] theorem casesOnAt
    {motive : ∀ {n : ℕ} {c : Cell txJ n}, q.At i c → Prop}
    (here : ∀ hi, motive (Program.here hi)) : motive h := by
  suffices ∀ w : Packet, ∀ hw : q.At i w.cell, motive hw by
    exact this ⟨n, c⟩ h
  intro w hw
  have e : q.slot i = w := hw.slot
  subst w
  exact here hw.lt

theorem off_succ : q.off (i+1) = q.off i + n := by
  rw [off, shiftBy_succ, h.extent]
  rfl

theorem bound (j : Fin n) : q.off i + j < q.size :=
  shiftBy_fits h.lt (by rw [h.extent]; exact j.isLt)

theorem edit (seam : ℕ → Endpt) (f : {m : ℕ} → ℕ → Cell txJ m → Cell txJ m) :
    (q.edit seam f).At i (f i c) := by
  induction h using casesOnAt
  exact Program.here ‹_›

theorem flatten {A : Type*}
    (f : {m : ℕ} → ℕ → Cell txJ m → Fin m → A) (d : A) (j : Fin n) :
    q.flatten f d (q.off i + j) = f i c j := by
  induction h using casesOnAt
  exact chain_at _ _ ‹_› _

theorem wire [Cur] (j : Fin n) :
    q.wire.leg (q.off i + j) = (c.leg stationI j).shift (mark i) :=
  h.flatten (fun i c j => (c.leg stationI j).shift (mark i)) default j

end At

/-! ## Specifications -/

variable (q)

structure FitsCell (i : ℕ) {n : ℕ} (c : Cell txJ n) : Prop where
  left : c.left.shift (mark i) = q.seam i
  right : c.right.shift (mark i) = q.seam (i+1)
  anchored : Anchored c.A
  prod : c.A.mm (q.prod i) = q.prod (i+1)

/-- Tasks fit together geometrically and algebraically. -/
structure Fits [Cur] (p : Port) : Prop where
  count_pos : 0 < q.count
  start : q.seam 0 = gate p
  stop : q.seam q.count = dest p
  prod_start : q.prod 0 = Mat.one 3
  prod_stop : q.prod q.count = matrixGoal p
  anchored (i : ℕ) : i ≤ q.count → Anchored (q.prod i)
  fits {i n : ℕ} {c : Cell txJ n} : q.At i c → q.FitsCell i c

def Works [Cur] : Prop :=
  ∀ ⦃i n : ℕ⦄ ⦃c : Cell txJ n⦄, q.At i c →
    c.Good stationI district maxSpan ∧ c.mold.Strict

def Hits [Cur] : Prop :=
  ∀ ⦃i n : ℕ⦄ ⦃c : Cell txJ n⦄, q.At i c → c.Ideal stationI district maxSpan

end Program

namespace Program

/-- Fixed-dimension, compact view of one slot. -/
structure View (q : ℋ Program) (i : ℋ ℕ) {n : ℕ}
    (c : ℋ (Cell txJ n)) (c₀ : Cell txJ n) : Prop where
  here : Ev (q.At i c)
  cv : Cv c c₀
  limit : c₀.Ideal flatI district maxSpan

/-- Persistent invariant. Slots fit exactly (geometrically and
algebraically), have fixed-dimensional views through ideal limits,
and partial products are subpower in both directions. Covers tuned
programs too, not required to hit the exact cell equations. -/
structure Safe (q : ℋ Program) (p : ℋ Port) : Prop where
  fits : Ev (q.Fits p)
  many (m : ℕ) : Ev (m ≤ q.count)
  count : K.Bd 0 (fun [_] => (q.count : ℝ))
  products {i : ℋ ℕ} : Ev (i ≤ q.count) → K.Bd 0 (q.prod i) ∧ K.Bd 0 (q.prod i).inv
  localize {i : ℋ ℕ} : Ev (i < q.count) →
    ∃ n : ℕ, ∃ c : ℋ (Cell txJ n), ∃ c₀ : Cell txJ n, View q i c c₀

/-- Invariant of preliminary and restored programs, including exact
hits (zeroes of all cell tests). -/
structure Ideal (q : ℋ Program) (p : ℋ Port) : Prop extends Safe q p where
  hits : Ev q.Hits

variable {q : ℋ Program} {p : ℋ Port} {i : ℋ ℕ} {n : ℕ}
    {c : ℋ (Cell txJ n)} {c₀ : Cell txJ n}

theorem View.index (h : View q i c c₀) : Ev (i < q.count) :=
  h.here.mono At.lt

/-- Verify a slot-wise condition in local views. -/
theorem Safe.patch (s : Safe q p)
    {P : ℋ (ℕ → Packet → Prop)}
    (h : ∀ i : ℋ ℕ, ∀ n : ℕ, ∀ c : ℋ (Cell txJ n), ∀ c₀ : Cell txJ n,
      View q i c c₀ → Ev (P i ⟨n, c⟩)) :
    Ev (∀ i < q.count, P i (q.slot i)) := by
  rw [Ev.forall_iff]
  intro i
  rw [Ev.imp_iff]
  intro hi
  obtain ⟨n, c, c₀, hc⟩ := s.localize hi
  evt [hc.here, h i n c c₀ hc] with hc h
  rwa [hc.slot]

theorem Safe.patch_at (s : Safe q p)
    {P : ℋ ({m : ℕ} → ℕ → Cell txJ m → Prop)}
    (h : ∀ i : ℋ ℕ, ∀ n : ℕ, ∀ c : ℋ (Cell txJ n), ∀ c₀ : Cell txJ n,
      View q i c c₀ → Ev (P i c)) :
    Ev (∀ (i n : ℕ) (c : Cell txJ n), q.At i c → P i c) := by
  evt [s.patch (P := fun i w => P i w.cell) h] with h
  intro i n c hc
  induction hc using At.casesOnAt
  exact h i ‹_›

/-- Find a local view containing a given leg. -/
theorem Safe.find (s : Safe q p) {k : ℋ ℕ} (hk : Ev (k < q.size)) :
    ∃ i : ℋ ℕ, ∃ n : ℕ, ∃ c : ℋ (Cell txJ n), ∃ c₀ : Cell txJ n,
      View q i c c₀ ∧ ∃ j : Fin n, Ev (k = q.off i + j) := by
  obtain ⟨i, hi⟩ := Ev.exists_iff.mp (hk.mono shiftBy_exists)
  obtain ⟨n, c, c₀, hc⟩ := s.localize (hi.mono And.left)
  refine ⟨i, n, c, c₀, hc, Ev.exists_finite.mp ?_⟩
  evt [hi, hc.here] with hi h
  rw [← h.extent]
  exact hi.2

end Program

/-! ## More combinatorics of a program -/

namespace Program

variable {q : Program} {i n : ℕ} {c : Cell txJ n}

theorem find_leg {k} (hk : k < q.size) :
    ∃ i n, ∃ c : Cell txJ n, q.At i c ∧ ∃ j : Fin n, k = q.off i + j := by
  obtain ⟨i, hi, r⟩ := shiftBy_exists hk
  exact ⟨_, _, _, here hi, r⟩

/-- Anchor used even for a nonjoining cell: left endpoint at zero;
otherwise the usual anchor (in particular, right endpoint at last).
Absolute times. -/
def bookmark (i : ℕ) (c : Cell txJ n) (j : Fin (n+1)) : Endpt :=
  ((c.mold.cut j).shift (mark i), if j = 0 then c.left.z else (c.block.anchor j).z)

/-- Absolute anchors along the wire. -/
def anchor (q : Program) : ℕ → Endpt :=
  stitch q.extent q.count q.seam (fun i => bookmark i (q.slot i).cell)

section
variable [Cur]

theorem Hits.works (h : q.Hits) : q.Works :=
  fun _ _ _ hc => ⟨(h hc).toGood, (h hc).strict⟩

structure Sound (q : Program) (p : Port) : Prop extends Fits q p where
  works : q.Works

namespace Sound
variable {p : Port} (h : q.Sound p)
include h

theorem count_le : q.count ≤ q.size := by
  have h1 : ∀ i < q.count, 1 ≤ q.extent i :=
    fun _ hi => (h.works (here hi)).1.length_pos
  simpa [size, off, shiftBy] using Finset.sum_le_sum (s := Finset.range q.count)
    (fun i hi => h1 i (Finset.mem_range.mp hi))

theorem pos : 0 < q.wire.n := lt_of_lt_of_le h.count_pos h.count_le

theorem glue (i : ℕ) (hi : i < q.count) :
    0 < q.extent i ∧
    bookmark i (q.slot i).cell 0 = q.seam i ∧
    bookmark i (q.slot i).cell (Fin.last _) = q.seam (i+1) := by
  have f := h.fits (here hi)
  have n := (h.works (here hi)).1.length_pos
  refine ⟨n, ?_, ?_⟩
  · rw [bookmark, ite_eq_left rfl]
    exact f.left
  · rw [bookmark, ite_eq_right (Fin.ne_of_val_ne n.ne'), Block.anchor_last]
    exact f.right

theorem start_anchor : q.anchor 0 = gate p := by
  have e := stitch_seam h.glue (Nat.zero_le _)
  rw [shiftBy_zero] at e
  exact e.trans h.start

theorem stop_anchor : q.anchor q.size = dest p :=
  (stitch_seam h.glue le_rfl).trans h.stop

theorem bookmark_slot (hc : q.At i c) (j : Fin (n+1)) :
    q.anchor (q.off i + j) = bookmark i c j := by
  induction hc using At.casesOnAt
  exact stitch_at h.glue ‹_› j

theorem leg_times {k} (hk : k < q.size) :
    (q.wire.leg k).start = (q.anchor k).time ∧
    (q.wire.leg k).stop = (q.anchor (k+1)).time := by
  obtain ⟨i, n, c, hc, j, rfl⟩ := find_leg hk
  rw [hc.wire j, Nat.add_assoc]
  exact ⟨congrArg Endpt.time (h.bookmark_slot hc j.castSucc).symm,
    congrArg Endpt.time (h.bookmark_slot hc j.succ).symm⟩

theorem cut {k} (hk : k ≤ q.size) : q.wire.cut k = (q.anchor k).time := by
  unfold Wire.cut
  rcases hk.eq_or_lt with rfl | hk
  · have hp : 0 < q.size := h.pos
    rw [ite_eq_right (show ¬ q.size < q.wire.n from lt_irrefl _)]
    simpa only [Nat.sub_add_cancel hp] using! (h.leg_times (Nat.sub_lt hp (by decide : 0 < 1))).2
  · exact (ite_eq_left (show k < q.wire.n from hk)).trans (h.leg_times hk).1

theorem cut_first : q.wire.cut 0 = gateTime := by
  rw [h.cut (Nat.zero_le _), h.start_anchor]
  rfl

theorem cut_last : q.wire.cut q.wire.n = gateTime + mark (board.shift p) :=
  (h.cut le_rfl).trans (congrArg Endpt.time h.stop_anchor)

theorem stop_eq {k} (hk : k < q.size) : (q.wire.leg k).stop = q.wire.cut (k+1) :=
  (h.leg_times hk).2.trans (h.cut hk).symm

variable (g : q.Hits)
include g

theorem anchor_slot (hc : q.At i c) (j : Fin (n+1)) :
    q.anchor (q.off i + j) = (c.block.anchor j).shift (mark i) := by
  rw [h.bookmark_slot hc, bookmark]
  split
  · subst j
    rw [(g hc).joined.first]
    rfl
  · rfl

theorem begin_anchor (hc : q.At i c) (j : Fin n) :
    q.anchor (q.off i + j) = ((c.block.cast j).begin).shift (mark i) := by
  simpa only [c.block.anchor_start] using! h.anchor_slot g hc j.castSucc

theorem finish_anchor (hc : q.At i c) (j : Fin n) :
    q.anchor (q.off i + j + 1) =
      ((c.block.cast j).finish stationI).shift (mark i) := by
  rw [Nat.add_assoc]
  simpa only [(g hc).joined.stop] using! h.anchor_slot g hc j.succ

end Sound
end

theorem Fits.edit [Cur] {p : Port} (g : q.Fits p)
    (seam : ℕ → Endpt)
    (f : {m : ℕ} → ℕ → Cell txJ m → Cell txJ m)
    (a : seam 0 = q.seam 0) (b : seam q.count = q.seam q.count)
    (hf : ∀ i n (c : Cell txJ n), q.At i c →
      (f i c).left.shift (mark i) = seam i ∧
      (f i c).right.shift (mark i) = seam (i+1) ∧
      (f i c).A = c.A) :
    (q.edit seam f).Fits p where
  count_pos := g.count_pos
  start := a.trans g.start
  stop := b.trans g.stop
  prod_start := g.prod_start
  prod_stop := g.prod_stop
  anchored := g.anchored
  fits := by
    intro i n c hc
    induction hc using At.casesOnAt
    rename_i hi
    have h0 := Program.here (q := q) hi
    obtain ⟨ha, hb, hm⟩ := hf _ _ _ h0
    change (q.edit seam f).FitsCell i (f i (q.slot i).cell)
    exact ⟨ha, hb, hm.symm ▸ (g.fits h0).anchored, by rw [hm]; exact (g.fits h0).prod⟩

end Program

namespace Program

variable {q : ℋ Program} {p : ℋ Port}

theorem Safe.edit (g : Safe q p)
    (seam : ℋ (ℕ → Endpt)) (f : ℋ ({m : ℕ} → ℕ → Cell txJ m → Cell txJ m))
    (hf : Ev ((q.edit seam f).Fits p))
    (hv : ∀ i : ℋ ℕ, ∀ n : ℕ, ∀ c : ℋ (Cell txJ n), ∀ c₀ : Cell txJ n,
      View q i c c₀ → Cv (f i c) c₀) :
    Safe (q.edit seam f) p where
  fits := hf
  many := g.many
  count := g.count
  products := g.products
  localize := by
    intro i hi
    obtain ⟨n, c, c₀, hc⟩ := g.localize hi
    exact ⟨n, f i c, c₀, hc.here.mono (fun h => h.edit _ _), hv i n c c₀ hc, hc.limit⟩

theorem Safe.max_extent (g : Safe q p) (f : ℕ → ℕ) :
    ∃ m : ℕ, Ev (∀ i < q.count, f (q.extent i) ≤ m) := by
  have h : Ev (∃ j < q.count, ∀ i < q.count, f (q.extent i) ≤ f (q.extent j)) := by
    evt [g.fits] with h
    obtain ⟨j, hj, e⟩ := (Finset.range q.count).exists_mem_eq_sup
      ⟨0, Finset.mem_range.mpr h.count_pos⟩ (fun i => f (q.extent i))
    exact ⟨j, Finset.mem_range.mp hj, fun _ hi =>
      le_trans (Finset.le_sup (f := fun i => f (q.extent i)) (Finset.mem_range.mpr hi)) e.le⟩
  obtain ⟨j, hj⟩ := Ev.exists_iff.mp h
  obtain ⟨n, c, c₀, hc⟩ := g.localize (hj.mono And.left)
  exact ⟨f n, by evt [hj, hc.here] with hj hc; rw [← hc.extent]; exact hj.2⟩

theorem Safe.total (g : Safe q p) (f : ℕ → ℕ) :
    K.Bd 0 (fun [_] => ((∑ i ∈ Finset.range q.count, f (q.extent i) : ℕ) : ℝ)) := by
  obtain ⟨m, hm⟩ := g.max_extent f
  apply ((g.count.mul (K.const_bd (m : ℝ))).mono (by simp)).mono_left
  evt [hm]
  rw [← Nat.cast_mul]
  simp only [Real.norm_natCast, Nat.cast_le]
  simpa using Finset.sum_le_sum (s := Finset.range q.count)
    (fun i hi => hm i (Finset.mem_range.mp hi))

theorem Safe.size (g : Safe q p) : K.Bd 0 (fun [_] => (q.size : ℝ)) :=
  g.total id

end Program

/-! ## The preliminary program -/

/-- The preliminary planner should find ideal programs on active wires. -/
def Plans (s : ℋ (Port → Program)) : Prop :=
  ∀ p : ℋ Port, Active p → Program.Ideal (s p) p

/-- An `ε`-defined family allows us to use the planner before dealing
with its construction (`Planner`, which shows `Plans template` under
`TxBase`). -/
def template : ℋ (Port → Program) :=
  Classical.epsilon (α := ℋ (Port → Program)) Plans

/-! ## Restoring after a change of the polygon

The polygon tells us the spatial positions and momentum *directions*.
At cuts we choose momenta of near the old length; there too we incorporate
seed variables for boosts and screen spins. The rejoining of each leg,
using stationary times within its cell, depends on only the two adjacent
seeds. Finally we choose kicks again to achieve jet targets.
-/

section
variable [Cur]

/-- A choice of nearby kick correction, to within a tiny distance tolerance
of optimal. -/
def rekick {n : ℕ} (c : Cell txJ n) : Kicks txJ n :=
  Classical.epsilon fun k => c.kickRead stationI k = 0 ∧
    ∀ k', c.kickRead stationI k' = 0 →
      dist k c.kicks ≤ dist k' c.kicks + K.val⁻¹

namespace Program

variable (q : Program) (P : Polygon)

/-- Update the anchor's pose by the polygon (before changes due to seeds). -/
def newPose (k : ℕ) : Pose :=
  if k = 0 ∨ k = q.size then (q.anchor k).z else
    let i := k-1
    let z := Ray.dflow stationI (P.t i) (q.anchor k).time (P.z i)
    (z.1, len (q.anchor k).z.2 • z.2)

/-- Ignore the seeds at wire extremities. -/
def trimSeed (k : ℕ) (u : X 2) : X 2 :=
  if k = 0 ∨ k = q.size then 0 else u

/-- New absolute anchor. -/
def placed (k : ℕ) (r : X 2) : Endpt :=
  Endpt.addSeed ((q.anchor k).cut, q.newPose P k) (q.trimSeed k r)

theorem placed_end {k : ℕ} (h : k = 0 ∨ k = q.size) (r : X 2) :
    q.placed P k r = q.anchor k := by
  rw [placed, newPose, ite_eq_left h, trimSeed, ite_eq_left h, Endpt.addSeed_zero]
  rfl

def rewriteSeam (u : Seed) (i : ℕ) : Endpt :=
  q.placed P (q.off i) (u (q.off i))

section one
variable (i : ℕ) {n : ℕ} (c : Cell txJ n)

def rewriteSpot (j : Fin n) : Spot :=
  (P.t (q.off i + j) - mark i, (c.mold.spot j).2)

def rewriteAnchor (j : Fin (n+1)) : Endpt :=
  (c.mold.cut j, q.newPose P (q.off i + j))

def replant (j : Fin (n+1)) (u : X 2) : Endpt :=
  (q.rewriteAnchor P i c j).addSeed (q.trimSeed (q.off i + j) u)

/-- Local ruling formula with adjacent seeds. -/
def pair (j : Fin n) : Flex := fun r =>
  (rejoin stationI (q.replant P i c j.castSucc r.1) (q.replant P i c j.succ r.2)
    (q.rewriteSpot P i c j)).direction stationI

def seeded (u : Seed) (j : Fin (n+1)) : Endpt :=
  q.replant P i c j (u (q.off i + j))

def replanted (u : Seed) : Cell txJ n :=
  let b := runBlock stationI (q.seeded P i c u) (q.rewriteSpot P i c)
  ((b.mold, c.A), b.setting, c.kicks)

def restoredCell (u : Seed) : Cell txJ n :=
  let b := q.replanted P i c u
  b.setKicks (rekick b)

end one

def flex : ℕ → Flex :=
  q.flatten (fun i c => q.pair P i c) default

/-- Restored program. -/
def restored (u : Seed) : Program :=
  q.edit (q.rewriteSeam P u) (fun i c => q.restoredCell P i c u)

end Program
end

/-! ## Bookkeeping of restoration -/

namespace Program

section
variable [Cur]

theorem Sound.planted {q : Program} {p : Port} {i n : ℕ} {c : Cell txJ n}
    (s : q.Sound p) (P : Polygon) (h : q.At i c) (j : Fin (n+1)) (r : X 2) :
    (q.replant P i c j r).shift (mark i) = q.placed P (q.off i + j) r := by
  rw [replant, Endpt.shift_addSeed, placed, s.bookmark_slot h]
  rfl

theorem Sound.restore {q : Program} {p : Port} (s : q.Sound p) (P : Polygon) (u : Seed) :
    (q.restored P u).Fits p := by
  unfold restored
  apply s.toFits.edit
  · rw [rewriteSeam, off, shiftBy_zero, q.placed_end P (.inl rfl), s.start_anchor, s.start]
  · rw [rewriteSeam, ← size, q.placed_end P (.inr rfl), s.stop_anchor, s.stop]
  · intro i n c hc
    change (q.seeded P i c u 0).shift (mark i) = _ ∧
      (q.seeded P i c u (Fin.last n)).shift (mark i) = _ ∧ c.A = c.A
    rw [seeded, s.planted P hc, seeded, s.planted P hc, rewriteSeam, rewriteSeam,
      hc.off_succ]
    exact ⟨rfl, rfl, rfl⟩

end

variable {q : ℋ Program} {p : ℋ Port}

theorem Ideal.restore (g : Ideal q p)
    (P : ℋ Polygon) (u : ℋ Seed)
    (hv : ∀ i : ℋ ℕ, ∀ n : ℕ, ∀ c : ℋ (Cell txJ n), ∀ c₀ : Cell txJ n,
      View q i c c₀ →
      Cv (q.restoredCell P i c u) c₀ ∧
      Ev ((q.restoredCell P i c u).Ideal stationI district maxSpan)) :
    Ideal (q.restored P u) p := by
  constructor
  · exact g.toSafe.edit (q.rewriteSeam P u) (fun i c => q.restoredCell P i c u)
      ((g.fits.and g.hits).mono fun h => Sound.restore ⟨h.1, h.2.works⟩ P u)
      (fun i n c c₀ hc => (hv i n c c₀ hc).1)
  · let pred : ℋ (ℕ → Packet → Prop) :=
      fun i w => (q.restoredCell P i w.cell u).Ideal stationI district maxSpan
    evt [g.toSafe.patch (P := pred) (fun i n c c₀ hc => (hv i n c c₀ hc).2)] with h
    intro i n c hc
    induction hc using At.casesOnAt
    exact h i ‹_›

end Program

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Transmit
