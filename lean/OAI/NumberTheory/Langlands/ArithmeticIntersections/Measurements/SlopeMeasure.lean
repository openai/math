module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LambdaLow
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! Planar intensity in slope and vertical coordinates (or with axes switched). -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Pointwise

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

/-- Law in the slope coordinate. -/
def slopeMeasure : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (1 / (2 * Real.sqrt (1 + x^2)^3)))

instance : NullSingletonClass slopeMeasure :=
  ⟨fun _ => withDensity_absolutelyContinuous _ _ (measure_singleton _)⟩

private def F (x : ℝ) := x / Real.sqrt (1 + x^2) / 2

private lemma deriv_F (x : ℝ) :
    HasDerivAt F (1 / (2 * Real.sqrt (1+x^2)^3)) x := by
  convert! ((hasDerivAt_id' x).div
    (((hasDerivAt_id' x).fun_pow 2).const_add 1 |>.sqrt (by positivity)) (by positivity)).div_const 2
    using 1
  have hx : 0 < 1 + x^2 := by positivity
  norm_num
  field_simp
  nlinarith only [Real.sq_sqrt hx.le]

open Topology

private lemma top_F : Tendsto F atTop (𝓝 (1/2)) := by
  have h : Tendsto (fun x : ℝ => Real.sqrt (1 / x^2 + 1)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop
      (tendsto_pow_atTop (by decide : 2 ≠ 0))).add_const 1).sqrt
  have h' := h.inv₀ one_ne_zero |>.div_const 2
  rw [inv_one] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [div_add_one (by positivity : x^2 ≠ 0), Real.sqrt_div (by positivity),
    Real.sqrt_sq hx.le, inv_div]
  rfl

private lemma bot_F : Tendsto F atBot (𝓝 (-(1/2))) := by
  apply (top_F.comp tendsto_neg_atBot_atTop).neg.congr
  intro x
  simp [F, neg_div]

private lemma integrable_slope_density :
    Integrable (fun x : ℝ => 1 / (2 * Real.sqrt (1+x^2)^3)) := by
  convert! (integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℝ)) (r := 3)
    (by norm_num)).div_const 2 using 1
  funext x
  rw [Real.norm_eq_abs, sq_abs, show (-3:ℝ)/2 = -(1/2 * ↑(3:ℕ)) by norm_num,
    Real.rpow_neg (by positivity), Real.rpow_mul_natCast (by positivity),
    ← Real.sqrt_eq_rpow]
  ring

instance : IsProbabilityMeasure slopeMeasure where
  measure_univ := by
    rw [slopeMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal integrable_slope_density,
      integral_of_hasDerivAt_of_tendsto deriv_F integrable_slope_density bot_F top_F]
    · norm_num
    · exact Eventually.of_forall fun x => by dsimp; positivity

theorem slopeMeasure_Iic (a : ℝ) :
    slopeMeasure (Iic a) = ENNReal.ofReal ((1 + a / Real.sqrt (1+a^2)) / 2) := by
  rw [slopeMeasure, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal integrable_slope_density.restrict,
    integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ => deriv_F x)
      integrable_slope_density.restrict bot_F]
  · unfold F; congr 1; ring
  · exact Eventually.of_forall fun x => by dsimp; positivity

theorem slopeMeasure_Ioc {a b : ℝ} (h : a ≤ b) :
    slopeMeasure (Ioc a b) =
      ENNReal.ofReal ((b / Real.sqrt (1+b^2) - a / Real.sqrt (1+a^2)) / 2) := by
  rw [slopeMeasure, withDensity_apply _ measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal integrable_slope_density.restrict,
    ← intervalIntegral.integral_of_le h,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => deriv_F x)
      integrable_slope_density.intervalIntegrable]
  · unfold F; rw [sub_div]
  · exact Eventually.of_forall fun x => by dsimp; positivity

private theorem slope_slice {v : ℝ} (hv : v ≠ 0) :
    ENNReal.ofReal (1/v^2) • Measure.map (fun x : ℝ => v * x) slopeMeasure =
      volume.withDensity (fun x => ENNReal.ofReal (1 / (2 * Real.sqrt (x^2 + v^2)^3))) := by
  simp only [slopeMeasure]
  change _ • Measure.map (fun x : ℝ => v • x) _ = _
  rw [map_smul_withDensity (by fun_prop) hv, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext x
  rw [Pi.smul_apply, smul_eq_mul, Module.finrank_self, pow_one, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ |v|⁻¹),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show 1 + (v⁻¹ * x)^2 = (x^2 + v^2)/v^2 by field_simp; ring,
    Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs]
  field_simp
  exact sq_abs _

/-- Slope formula, also allowing switched axes. -/
theorem map_slopeMeasure_prod_Λ_of_volumePreserving
    {φ : ℝ × ℝ → Plane} (hp : MeasurePreserving φ)
    (hn : ∀ x v, ‖φ (x, v)‖ = Real.sqrt (x^2 + v^2)) :
    Measure.map (fun p => φ (p.1 * p.2, p.2)) (slopeMeasure.prod (Λ ℝ)) = Λ Plane := by
  let D := fun z : Plane => ENNReal.ofReal (1/(2 * ‖z‖^3))
  have hD : Measurable D := by unfold D; fun_prop
  have hm := hp.measurable
  refine (Measure.ext_iff_lintegral _).mpr fun f hf => ?_
  rw [lintegral_map hf (by fun_prop), lintegral_prod_symm _ (by fun_prop), Λ_plane,
    lintegral_withDensity_eq_lintegral_mul _ hD hf,
    ← hp.lintegral_comp (hD.mul hf), Measure.volume_eq_prod,
    lintegral_prod_symm (fun a => (D * f) (φ a)) ((hD.mul hf).comp hm).aemeasurable,
    Λ_real, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) ?_]
  · refine lintegral_congr_ae ?_
    have : ∀ᵐ v : ℝ ∂volume, v ≠ 0 := by simp [ae_iff]
    filter_upwards [this] with v hv
    have ht : Measurable (fun x => f (φ (x, v))) := by fun_prop
    simp only [Pi.mul_apply, D, hn, mul_comm _ v]
    rw [← lintegral_map ht (by fun_prop), ← smul_eq_mul, ← lintegral_smul_measure,
      slope_slice hv, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) ht]
    rfl
  · apply Measurable.lintegral_prod_right
    unfold Function.uncurry; fun_prop

theorem map_slopeMeasure_prod_Λ :
    Measure.map (fun p => Complex.mk (p.1 * p.2) p.2) (slopeMeasure.prod (Λ ℝ)) = Λ Plane := by
  refine map_slopeMeasure_prod_Λ_of_volumePreserving
    (φ := fun p => Complex.mk p.1 p.2)
    (Complex.volume_preserving_equiv_real_prod.symm _) ?_
  intro x v
  simp only [Complex.norm_def, Complex.normSq_apply, ← sq]

theorem map_slopeMeasure_prod_Λ_swap :
    Measure.map (fun p => Complex.mk p.2 (p.1 * p.2)) (slopeMeasure.prod (Λ ℝ)) = Λ Plane := by
  refine map_slopeMeasure_prod_Λ_of_volumePreserving
    (φ := Complex.measurableEquivRealProd.symm ∘ Prod.swap) ?_ ?_
  · apply MeasurePreserving.comp (Complex.volume_preserving_equiv_real_prod.symm _)
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  · intro x v
    change ‖Complex.mk v x‖ = _
    rw [add_comm]
    simp only [Complex.norm_def, Complex.normSq_apply, ← sq]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
