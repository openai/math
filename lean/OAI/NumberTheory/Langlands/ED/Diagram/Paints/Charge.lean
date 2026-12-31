module

public import OAI.NumberTheory.Langlands.ED.Diagram.Boxing.BoxLeft
public import OAI.NumberTheory.Langlands.ED.Diagram.Paints.Measure

/-!
# Charge control and additivity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Diagram

open ArithmeticIntersections
open scoped Ac

variable [Division] {d : Type} [Fintype d]
variable {R : Arith}

open scoped InnerProductSpace
open Set _root_.MeasureTheory Filter _root_.Topology

variable {A : Diagram d R.B}
variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
variable {m : A.EMeter S} {E F : Set S}

namespace Paints

open MeasureTheory.Langlands

variable [PencilExtension.{0}] [Division.Laws] [R.Coherent] {s : Scalar R}
    (pm : A.Paints m) (ha : s.Horizontal A) (hs : s.Valid)
include pm ha hs

theorem charge_univ (x) : A.charge s m x univ = s.vec A x := by
  apply hs.ext_vec
  intro B hb
  have p := ha.product_cross hs hb
  have hx := (ha.cross hs hb).family hs
  let i : Boxing A B (s.cross A B) := p.splitting
  rw [i.test_charge hx pm ha hb .univ,
    (i.paints_onLeft hx pm).price_univ hx, hs.inner_vec ha hb]
  rfl

theorem charge_union (hE : MeasurableSet E) (hF : MeasurableSet F)
    (d : Disjoint E F) (x) :
    A.charge s m x (E ∪ F) = A.charge s m x E + A.charge s m x F := by
  apply hs.ext_vec
  intro B hb
  have p := ha.product_cross hs hb
  have hx := (ha.cross hs hb).family hs
  let i : Boxing A B (s.cross A B) := p.splitting
  rw [inner_add_right, i.test_charge hx pm ha hb (hE.union hF),
    i.test_charge hx pm ha hb hE, i.test_charge hx pm ha hb hF,
    (i.paints_onLeft hx pm).price_union hx hE hF d]

theorem charge_additive (x) : EventAdditive (A.charge s m x) :=
  ⟨fun a b c => pm.charge_union ha hs a b c x⟩

theorem charge_bound (hE : MeasurableSet E) (x) :
    ‖A.charge s m x E‖ ^ 2 ≤ m.law.real E * (A.price m x x E).re := by
  rw [charge, price]
  rcases (measureReal_nonneg (μ := m.law) (s := E)).eq_or_lt with z | z
  · simp [← z]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos z, mul_pow, Complex.real_smul,
    Complex.re_ofReal_mul, ← mul_assoc, ← pow_two]
  exact mul_le_mul_of_nonneg_left ((pm.slice_horizontal ha hs hE z).norm_sq_le hs x)
    (sq_nonneg _)

theorem charge_small {ι : Type*} {L : Filter ι} {E : ι → Set S}
    (hE : ∀ᶠ i in L, MeasurableSet (E i))
    (small : Tendsto (fun i => m.law.real (E i)) L (𝓝 0)) (x) :
    Tendsto (fun i => A.charge s m x (E i)) L (𝓝 0) := by
  have h := pm.price_small (ha.family hs) hE small x x
  have k := (small.mul (Complex.continuous_re.continuousAt.tendsto.comp h)).sqrt
  rw [zero_mul, Real.sqrt_zero] at k
  refine squeeze_zero_norm' ?_ k
  filter_upwards [hE] with i hi
  exact Real.le_sqrt_of_sq_le (pm.charge_bound ha hs hi x)

theorem hasSum_charge {ι : Type*} [Countable ι] (x) {E : ι → Set S}
    (hm : ∀ i, MeasurableSet (E i)) (hd : Pairwise (Function.onFun Disjoint E)) :
    HasSum (fun i => A.charge s m x (E i)) (A.charge s m x (⋃ i, E i)) :=
  (pm.charge_additive ha hs x).hasSum m.law (fun a b => pm.charge_small ha hs a b x) hm hd

end Paints
end OAI.NumberTheory.Langlands.ED.Diagram
