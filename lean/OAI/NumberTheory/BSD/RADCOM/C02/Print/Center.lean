module

public import OAI.NumberTheory.BSD.RADCOM.C02.Print.Table
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.PushesGets
import OAI.NumberTheory.HeckeWeil.T.Comparison
import OAI.NumberTheory.HeckeWeil.T.Width.Hub

/-!
# Deck estimates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Print
open Stamp OAI.NumberTheory.HeckeWeil.T Filter Printer
open scoped Classical

variable {I : Type 1} {K : Type} [Field K] [CharZero K] {S : Setup K I}
variable {r : ℝ}

theorem _root_.OAI.NumberTheory.BSD.RADCOM.Stamp.SeqClose.near_left {R : I → Type} {x y : ∀ i, Gen K (R i)}
    (h : SeqClose S x y r) : Near S.u x :=
  .centered ((h _ (lt_add_one _)).mono fun _ hi => hi.fwd.left)

theorem _root_.OAI.NumberTheory.BSD.RADCOM.Stamp.SeqClose.near_right {R : I → Type} {x y : ∀ i, Gen K (R i)}
    (h : SeqClose S x y r) : Near S.u y :=
  .centered ((h _ (lt_add_one _)).mono fun _ hi => hi.fwd.right)

attribute [local instance] na_full

namespace Table
variable (T : Table S) {A B : Rows I} {x y : Slip K A}

theorem le_lift_of_gets (h : ∀ c : ℝ, r < c →
    ∀ᶠ a in pouch S.u, Gen.Gets (S.C a.1) 1 a.2 c (x a.1) (y a.1)) :
    T.deck A x ≤ (T.X A).lift (T.deck A y) r := by
  have hb : Before S (fun i => (x i).shift 0) (fun i => (y i).shift r) := by
    refine .of_pouch fun ε hε => ?_
    filter_upwards [h (r + ε) (lt_add_of_pos_right _ hε)] with _ hi
    exact (hi.shift ..).mono (by linarith)
  have hx : Near S.u x := hb.near_out
  have hy : Near S.u y := hb.near_in
  have hh := T.le_of_before hb
  rwa [T.deck_shift hx, T.deck_shift hy, Moment.Plate.lift_zero] at hh

theorem le_lift_of_pushes
    (h : ∀ c : ℝ, r < c → ∀ᶠ i in S.u, Gen.Pushes (S.C i) (y i) (x i) c) :
    T.deck A x ≤ (T.X A).lift (T.deck A y) r :=
  T.le_lift_of_gets fun c hc => (pouch_lift (h c hc)).mono fun _ hi =>
    (hi.gets (S.na _)).weaken (Finset.empty_subset _)

theorem close_deck (h : SeqClose S x y r) :
    T.deck A x ≤ (T.X A).lift (T.deck A y) r ∧ T.deck A y ≤ (T.X A).lift (T.deck A x) r :=
  ⟨T.le_lift_of_pushes (fun c hc => (h c hc).mono fun _ hi => hi.rev),
   T.le_lift_of_pushes (fun c hc => (h c hc).mono fun _ hi => hi.fwd)⟩

theorem push_o_le {m : RowsMat K A B} (h : ∀ c : ℝ, r < c →
    ∀ᶠ i in S.u, ∀ b a, (S.C i).scalar (m i b a) ≤ ↑c) :
    T.push m (T.X A).o ≤ (T.X B).lift (T.X B).o r := by
  rw [← T.deck_wire, T.push_deck _ .wire, ← T.deck_wire]
  refine T.le_lift_of_pushes fun c hc => ?_
  filter_upwards [h c hc] with i hi
  refine ⟨Gen.in_wire (Finset.mem_insert_self ..),
    (Gen.in_wire (Finset.mem_insert_self ..)).left _, (m i).transpose, ?_, ?_⟩
  · intro a b
    simpa [Gen.left, Gen.wire] using hi b a
  · simp [Gen.left, Gen.wire, Matrix.one_apply, finsum_eq_sum_of_fintype]

theorem push_o {m : RowsMat K A B} (h : ∀ c : ℝ, 0 < c →
    ∀ᶠ i in S.u, ∀ b a, (S.C i).scalar (m i b a) ≤ ↑c) :
    T.push m (T.X A).o ≤ (T.X B).o :=
  (T.push_o_le h).trans (Moment.Plate.lift_zero ..).le

theorem deck_scale (hx : Near S.u x) {a : I → K}
    (h : ∀ c : ℝ, r < c → ∀ᶠ i in S.u, (S.C i).scalar (a i) ≤ ↑c) :
    T.deck A (fun i => (x i).set (a i • (x i).T)) ≤
      (T.X A).lift (T.deck A x) r := by
  refine T.le_lift_of_gets fun c hc => ?_
  filter_upwards [hx.in_pouch, pouch_lift (h c hc)] with _ h1 h2 using .scale h1 _ h2


theorem push_rat (q : ℚ) (x : T.X A) : T.push (fun _ => (q : K) • 1) x ≤ x := by
  obtain ⟨x, hx, rfl⟩ := T.repr x
  rw [T.push_deck _ hx]
  simpa [Gen.left, Gen.set, Moment.Plate.lift_zero] using
    (T.deck_scale hx (a := fun _ => q) (S.rat q))

end Table

/-- Match columns along a correspondence covering both supports.
E.g. a partial bijection preserving view, scores, coefficients at nonzero columns. -/
def Copy {K R : Type} [Zero K] (g h : Gen K R) : Prop :=
  ∃ (Z : Type) (x : Z → g.X) (y : Z → h.X),
    (∀ p i j, g.view.rel p (x i) (x j) ↔ h.view.rel p (y i) (y j)) ∧
    (∀ i, g.s (x i) = h.s (y i)) ∧ (∀ r i, g.T r (x i) = h.T r (y i)) ∧
    (∀ r i, g.T r i ≠ 0 → i ∈ Set.range x) ∧ (∀ r i, h.T r i ≠ 0 → i ∈ Set.range y)

theorem Copy.symm {K R : Type} [Zero K] {g h : Gen K R} (e : Copy g h) : Copy h g := by
  obtain ⟨Z, x, y, v, s, t, cg, ch⟩ := e
  exact ⟨Z, y, x, fun _ _ _ => (v ..).symm, fun _ => (s _).symm,
    fun _ _ => (t ..).symm, ch, cg⟩


variable {A : Rows I} {x y : Slip K A}

theorem Printer.Before.copy (hx : Near S.u x) (hy : Near S.u y)
    (h : ∀ᶠ i in S.u, Copy (x i) (y i)) : Before S x y := by
  refine .of_pouch fun ε hε => ?_
  filter_upwards [hx.in_pouch, hy.in_pouch, pouch_lift h] with a ix iy ⟨_, p, q, v, s, t, cx, cy⟩
  refine .piece ix iy p q 1 v ?_ (by simpa using t) cx (fun r i hi _ => cy r i hi)
  intro i
  rw [Tariff.scalar_one, s, zero_add]
  exact WithBot.coe_le_coe.mpr (le_add_of_nonneg_right hε.le)

theorem Table.deck_copy (T : Table S) (hx : Near S.u x) (hy : Near S.u y)
    (h : ∀ᶠ i in S.u, Copy (x i) (y i)) : T.deck A x = T.deck A y :=
  le_antisymm (T.le_of_before (.copy hx hy h))
    (T.le_of_before (.copy hy hx (h.mono fun _ hi => hi.symm)))

end OAI.NumberTheory.BSD.RADCOM.Print
