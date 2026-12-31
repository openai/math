module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathPair.Formula
import OAI.Probability.Langlands.CappedBasic

/-!
# Upper bound: gate estimate, wire moment
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathPair

open Probability.Langlands

open Arith _root_.MeasureTheory Filter
open scoped Ac NNReal _root_.Topology


variable {C : Ac.{0}} [Tensor C]

/-- Just enough call calculus to treat generic flags and local lattices alike. -/
structure Harness (r : C → ℝ) where
  nonneg : ∀ X, 0 ≤ r X
  one : r (tUnit C) = 1
  F : C → Type
  unit : F (tUnit C)
  pair : ∀ {X Y}, F X → F Y → F (X ⊗ₒ Y)
  law : ∀ {X Y}, F X → F Y → Mor X Y → Measure ℝ
  finite {X Y} (x : F X) (y : F Y) (f) : IsFiniteMeasure (law x y f)
  identity {X} (x : F X) :
    law x x (aid X) = ENNReal.ofReal (r X) • Measure.dirac 0
  zero {X Y} (x : F X) (y : F Y) : law x y 0 = 0
  tensor {X Y U V} (x : F X) (y : F Y) (u : F U) (v : F V) (f g) :
    law (pair x u) (pair y v) (f ⊗ₐ g) = law x y f ∗ law u v g
  add {X Y} (x : F X) (y : F Y) (f g s) :
    callPayoff (law x y (f+g)) s ≤ callPayoff (law x y f) s + callPayoff (law x y g) s
  seq {X Y Z} (x : F X) (y : F Y) (z : F Z) (f g s t) :
    callPayoff (law x z (f ≫ₐ g)) (s+t) ≤
      callPayoff (law x y f) s + callPayoff (law y z g) t
  assoc {X Y Z} (x : F X) (y : F Y) (z : F Z) :
    callPayoff (law (pair (pair x y) z) (pair x (pair y z)) (tAssoc ..).hom) 0 = 0

namespace Harness

variable {r : C → ℝ} (h : Harness r) {X Y Z : C}

attribute [local instance] Harness.finite

lemma left (x : h.F X) (y : h.F Y) (z : h.F Z) (f s) :
    callPayoff (h.law (h.pair z x) (h.pair z y) (Z ◁ₐ f)) s =
      r Z * callPayoff (h.law x y f) s := by
  rw [h.tensor, h.identity, Measure.conv_smul_left, Measure.dirac_zero_conv,
    callPayoff_smul_measure, ENNReal.toReal_ofReal (h.nonneg _)]

lemma right (x : h.F X) (y : h.F Y) (z : h.F Z) (f s) :
    callPayoff (h.law (h.pair x z) (h.pair y z) (f ▷ₐ Z)) s =
      r Z * callPayoff (h.law x y f) s := by
  rw [h.tensor, Measure.conv_comm, h.identity, Measure.conv_smul_left, Measure.dirac_zero_conv,
    callPayoff_smul_measure, ENNReal.toReal_ofReal (h.nonneg _)]

lemma sum (x : h.F X) (y : h.F Y) {I : Type} (f : I → Mor X Y) (s : ℝ) (t : Finset I) :
    callPayoff (h.law x y (∑ i ∈ t, f i)) s ≤ ∑ i ∈ t, callPayoff (h.law x y (f i)) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [h.zero, callPayoff]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h.add ..).trans (add_le_add le_rfl ih)

lemma pre {x : h.F X} (y : h.F Y) {z : h.F Z} {f g s}
    (hf : callPayoff (h.law x y f) 0 = 0) :
    callPayoff (h.law x z (f ≫ₐ g)) s ≤ callPayoff (h.law y z g) s := by
  simpa only [hf, zero_add] using h.seq x y z f g 0 s

lemma gate (T : PairTest X Y) (f : Mor X Y)
    (a : h.F X) (b : h.F Y) (x : h.F T.X) (y : h.F T.Y) (u : h.F T.U) (v : h.F T.V)
    (hi : ∀ i, callPayoff (h.law x (h.pair u a) (T.enter i)) 0 = 0)
    (ho : ∀ i, callPayoff (h.law (h.pair b y) v (T.exit i)) 0 = 0) (s : ℝ) :
    callPayoff (h.law (h.pair x y) (h.pair u v) (T.eval f)) s ≤
      Fintype.card T.L * (r T.U * (r T.Y * callPayoff (h.law a b f) s)) := by
  unfold PairTest.eval
  apply (h.sum ..).trans
  rw [← Finset.card_univ, ← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro i _
  unfold PairTest.term
  apply (h.pre (h.pair (h.pair u a) y) (by rw [h.right, hi, mul_zero])).trans
  apply (h.pre _ (h.assoc ..)).trans
  have bound := h.seq (h.pair u (h.pair a y)) (h.pair u (h.pair b y)) (h.pair u v)
    (T.U ◁ₐ (f ▷ₐ T.Y)) (T.U ◁ₐ T.exit i) s 0
  rw [h.left, h.left, ho, mul_zero, add_zero, add_zero, h.right] at bound
  exact bound

def power (s : Shape) (x : h.F X) : h.F (s.eval (fun _ => X)) :=
  Shape.rec (motive := fun p => h.F (p.eval (fun _ => X)))
    h.unit x (fun _ _ => h.pair) s

lemma card_one : Fintype.card Shape.one.pos = 0 :=
  Fintype.card_empty

lemma card_leaf : Fintype.card Shape.leaf.pos = 1 :=
  Fintype.card_unit

lemma card_pair (p q : Shape) : Fintype.card (p.pair q).pos =
    Fintype.card p.pos + Fintype.card q.pos := Fintype.card_sum

lemma moment (s : Shape) (x : h.F X) (y : h.F Y) (f : Mor X Y) (d : ℝ) :
    thermalZ (h.law (h.power s x) (h.power s y) (s.map (fun _ => f))) d =
      thermalZ (h.law x y f) d ^ Fintype.card s.pos := by
  induction s with
  | one =>
    change thermalZ (h.law h.unit h.unit (aid (tUnit C))) d = _
    rw [h.identity, h.one, ENNReal.ofReal_one, one_smul, thermalZ_dirac,
      zero_div, Real.exp_zero, card_one, pow_zero]
  | leaf => rw [card_leaf, pow_one]; rfl
  | pair p q ih ij =>
    change thermalZ (h.law
      (h.pair (h.power p x) (h.power q x))
      (h.pair (h.power p y) (h.power q y))
      ((p.map (fun _ => f)) ⊗ₐ (q.map (fun _ => f)))) d = _
    rw [h.tensor, thermalZ_conv, ih, ij, card_pair, pow_add]

end Harness

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.BathPair
