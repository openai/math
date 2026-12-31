module

public import OAI.NumberTheory.Langlands.BTDefs
public import OAI.Geometry.Langlands.Rescaled.LanglandsRescaled
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Metric rescaling of a BT lattice

Like `Weight`, this rescales the rank by `c`. Additionally distances
and shift times scale by `c`, so BT mass is unchanged.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.Rescaled

open NumberTheory.Langlands

variable {c : PosReal} {X : Type*} [Lattice X]

instance : Lattice (Rescaled c X) :=
  letI : LE (Rescaled c X) := ⟨fun x y => x.val ≤ y.val⟩
  letI : LT (Rescaled c X) := ⟨fun x y => x.val < y.val⟩
  letI : Max (Rescaled c X) := ⟨fun x y => ⟨x.val ⊔ y.val⟩⟩
  letI : Min (Rescaled c X) := ⟨fun x y => ⟨x.val ⊓ y.val⟩⟩
  val_injective.lattice val Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

def orderIso : Rescaled c X ≃o X where
  toEquiv := equiv
  map_rel_iff' := Iff.rfl

lemma le_def {x y : Rescaled c X} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

@[simp] lemma val_sup (x y : Rescaled c X) : (x ⊔ y).val = x.val ⊔ y.val := rfl

@[simp] lemma val_inf (x y : Rescaled c X) : (x ⊓ y).val = x.val ⊓ y.val := rfl

variable [Ranked X]

instance : Ranked (Rescaled c X) where
  rk x := c * rk x.val
  rk_strictMono _ _ h := mul_lt_mul_of_pos_left (rk_strictMono h) c.property
  rk_sup_add_rk_inf x y := by
    rw [val_sup, val_inf, ← mul_add, rk_sup_add_rk_inf, mul_add]

@[simp] lemma rk_def (x : Rescaled c X) : rk x = c * rk x.val := rfl

@[simp] lemma gap_eq_mul (x y : Rescaled c X) : gap x y = c * gap x.val y.val := by
  rw [gap, gap, rk_def, rk_def, val_inf, mul_sub]

@[simp] lemma rdist_eq_mul (x y : Rescaled c X) : rdist x y = c * rdist x.val y.val := by
  rw [rdist, rdist, gap_eq_mul, gap_eq_mul, mul_add]

private lemma scale_rank_metric :
    letI := Ranked.metricSpace X
    Ranked.metricSpace (Rescaled c X) =
      (inferInstance : MetricSpace (Rescaled c X)) := by
  let := Ranked.metricSpace X
  ext x y
  exact rdist_eq_mul x y

instance [RankCC X] : RankCC (Rescaled c X) where
  complete x y := by
    rw [scale_rank_metric]
    let := Ranked.metricSpace X
    apply uniformEquiv.isUniformEmbedding.isComplete_iff.mp
    rw [show ⇑(uniformEquiv (c := c) (X := X)) = orderIso from rfl, OrderIso.image_Icc]
    exact RankCC.complete _ _

open MeasureTheory

private lemma ici_indicator (g : ℝ → ℝ) (c : PosReal) :
    (Set.Ici 0).indicator (fun t => g (t / c)) =
      fun t => (Set.Ici 0).indicator g (t / c) := by
  funext t
  simp only [Set.indicator, Set.mem_Ici, le_div_iff₀ c.property, zero_mul]

private lemma ici_integral (g : ℝ → ℝ) (c : PosReal) :
    (∫ t in Set.Ici 0, g (t / c)) = c * ∫ t in Set.Ici 0, g t := by
  rw [← integral_indicator measurableSet_Ici, ici_indicator, Measure.integral_comp_div,
    abs_of_pos c.property, integral_indicator measurableSet_Ici, smul_eq_mul]

private lemma ici_integrable {g : ℝ → ℝ} (h : IntegrableOn g (Set.Ici 0)) (c : PosReal) :
    IntegrableOn (fun t => g (t / c)) (Set.Ici 0) := by
  rwa [← integrable_indicator_iff measurableSet_Ici, ici_indicator,
    integrable_comp_div_iff _ c.property.ne', integrable_indicator_iff measurableSet_Ici]

variable [BT X]

instance : BT (Rescaled c X) where
  mass := BT.mass X
  mass_nonneg := BT.mass_nonneg
  shift x t := ⟨shift x.val (t / c)⟩
  shift_zero x := by rw [zero_div, shift_zero]
  shift_shift x s t := by rw [add_div, shift_shift]
  shift_mono h k := shift_mono (le_def.mp h) (div_le_div_of_nonneg_right k c.property.le)
  rk_shift x t := by
    rw [rk_def, rk_def, rk_shift, mul_add, mul_left_comm _ (BT.mass X),
      mul_div_cancel₀ _ c.property.ne']
  integrable_gap x y := by
    simp only [gap_eq_mul]
    exact (ici_integrable (BT.integrable_gap x.val y.val) c).const_mul _

@[simp] lemma mass (c : PosReal) (X : Type*) [Lattice X] [Ranked X] [BT X] :
    BT.mass (Rescaled c X) = BT.mass X := rfl

@[simp] lemma val_shift (x : Rescaled c X) (t : ℝ) :
    (shift x t).val = shift x.val (t / c) := rfl

@[simp] lemma d₂_eq_mul (x y : Rescaled c X) : d₂ x y = c * d₂ x.val y.val := by
  simp only [d₂, gap_eq_mul, val_shift, integral_const_mul]
  rw [ici_integral (fun t => gap y.val (shift x.val t)),
    ici_integral (fun t => gap x.val (shift y.val t)),
    ← mul_add, ← mul_add, ← mul_assoc (c : ℝ), ← sq, mul_left_comm (2 : ℝ),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq c.property.le]

instance [MetricSpace X] [BTMetric X] : BTMetric (Rescaled c X) where
  dist_eq_d₂ x y := by rw [dist_eq, d₂_eq_mul, dist_eq_d₂]

end OAI.Geometry.Langlands.Rescaled
