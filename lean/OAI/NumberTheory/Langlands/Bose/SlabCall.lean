module

public import OAI.NumberTheory.Langlands.Bose.Calls
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Plane
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LambdaLow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LambdaProjection
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Liquid intensity: slab call estimate -/

noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace
open ArithmeticIntersections.Measurements Real

private theorem inv_sq {r : ℝ} (hr : 0 < r) :
    ∫⁻ y : ℝ, ENNReal.ofReal (r^2 + y^2)⁻¹ = ENNReal.ofReal (π / r) := by
  have h : (∫ y : ℝ, (r^2+y^2)⁻¹) = π / r := by
    have he (y : ℝ) : (r^2+y^2)⁻¹ = (r^2)⁻¹ * (1 + (r⁻¹ • y)^2)⁻¹ := by
      rw [smul_eq_mul]; field_simp
    simp only [he]
    rw [integral_const_mul, Measure.integral_comp_smul volume (fun y => (1 + y^2)⁻¹),
      integral_univ_inv_one_add_sq, Module.finrank_self, pow_one, inv_inv, abs_of_pos hr,
      smul_eq_mul]
    field_simp
  rw [← h, ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun _ => by positivity)]
  by_contra hi
  rw [integral_undef hi] at h
  exact absurd h (ne_of_lt (by positivity))

private theorem point (w z : ℂ) {r : ℝ} (hr : 0 < r) :
    (1 / (2*‖z‖^3)) * max (⟪w, z⟫ - ‖w‖*r) 0 ≤
      (‖w‖/2) * (r^2 + z.im^2)⁻¹ := by
  refine le_trans (mul_le_mul_of_nonneg_left (max_le_max
    (sub_le_sub_right (real_inner_le_norm w z) _) le_rfl) (by positivity)) ?_
  rw [← mul_sub]
  rcases le_or_gt ‖z‖ r with hz|hz
  · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (sub_nonpos.mpr hz)),
      mul_zero]
    positivity
  rw [max_eq_left (mul_nonneg (norm_nonneg _) (sub_nonneg.mpr hz.le))]
  have hz' := hr.trans hz
  field_simp
  rw [mul_assoc, mul_comm (_^3)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hi : z.im^2 ≤ ‖z‖^2 := sq_le_sq.mpr (by simpa using Complex.abs_im_le_norm z)
  calc
    _ ≤ (‖z‖-r) * (r^2 + r*‖z‖ + ‖z‖^2) :=
      mul_le_mul_of_nonneg_left (add_le_add (le_add_of_nonneg_right (by positivity)) hi)
        (sub_nonneg.mpr hz.le)
    _ ≤ _ := by linarith [show 0 < r^3 by positivity]

private theorem plane_bound (w : ℂ) {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) :
    (∫⁻ z : ℂ, if |z.re| ≤ a then
      ENNReal.ofReal (max (⟪w, z⟫ - ‖w‖*r) 0) else 0 ∂Λ ℂ) ≤
      ENNReal.ofReal (4 * ‖w‖ * a / r) := by
  rw [Λ_plane, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
    (Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) measurable_const)]
  let f := (Icc (-a) a).indicator fun _ => ENNReal.ofReal (‖w‖/2)
  let g (y : ℝ) := ENNReal.ofReal (r^2 + y^2)⁻¹
  have hf : Measurable f := measurable_const.indicator measurableSet_Icc
  have hg : Measurable g := by unfold g; fun_prop
  calc
    _ ≤ ∫⁻ z : ℂ, f z.re * g z.im := by
      refine lintegral_mono fun z => ?_
      rw [Pi.mul_apply]
      split_ifs with h
      · unfold f g
        rw [indicator_of_mem (show z.re ∈ Icc (-a) a from abs_le.mp h),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (point w z hr)
      · simp
    _ = ∫⁻ z : ℝ × ℝ, f z.1 * g z.2 :=
      Complex.volume_preserving_equiv_real_prod.lintegral_comp
        (show Measurable (fun z : ℝ × ℝ => f z.1 * g z.2) by fun_prop)
    _ ≤ _ := by
      rw [Measure.volume_eq_prod, lintegral_prod_mul hf.aemeasurable hg.aemeasurable]
      unfold f g
      rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, volume_Icc,
        inv_sq hr, sub_neg_eq_add, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = π * ‖w‖ * a / r := by ring
        _ ≤ _ := by gcongr; exact pi_le_four

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem project {u : E} (hu : ‖u‖ = 1) (v : E) (f : ℝ × ℝ → ℝ≥0∞)
    (hf : Measurable f) :
    ∃ w : ℂ, ‖w‖ = ‖v‖ ∧
      (∫⁻ z, f (⟪u, z⟫, ⟪v, z⟫) ∂Λ E) = ∫⁻ z : ℂ, f (z.re, ⟪w, z⟫) ∂Λ ℂ := by
  let x := ⟪u, v⟫
  let d := v - x • u
  let y := ‖d‖
  refine ⟨⟨x, y⟩, ?_, ?_⟩
  · suffices ‖Complex.mk x y‖^2 = ‖v‖^2 from
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
    rw [Complex.sq_norm, Complex.normSq_apply]
    change x*x + ‖v - x • u‖ * ‖v - x • u‖ = ‖v‖^2
    rw [← sq, ← sq, norm_sub_sq_real, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, real_inner_comm u v]
    unfold x; ring
  have h (z : ℂ) : ⟪Complex.mk x y, z⟫ = x*z.re + y*z.im := by
    simp [Complex.inner, mul_comm]
  simp only [h]
  by_cases hd : d = 0
  · have h' (z : ℂ) : z.re = ⟪(1:ℂ), z⟫ := by simp [Complex.inner]
    have hv : v = x • u := sub_eq_zero.mp hd
    simp only [y, hd, norm_zero, zero_mul, add_zero, hv, real_inner_smul_left, h']
    have hm : Measurable (fun t => f (t, x*t)) := by fun_prop
    rw [← lintegral_map hm (by fun_prop), map_Λ_inner_unit hu]
    conv_rhs => rw [← lintegral_map hm (by fun_prop),
      map_Λ_inner_unit (by simp)]
  let w := y⁻¹ • d
  have hy : 0 < y := norm_pos_iff.mpr hd
  have hw : ‖w‖ = 1 := by simp [w, y, norm_smul, hd]
  have huw : ⟪u, w⟫ = 0 := by
    simp [w, d, real_inner_smul_right, inner_sub_right, hu, x]
  rw [← map_Λ_inner_pair hu hw huw, lintegral_map (by fun_prop) (measurable_inner_pair ..)]
  have hv : v = x • u + y • w := by
    simp [w, smul_smul, hy.ne', d]
  simp only [hv, inner_add_left, real_inner_smul_left]

public theorem slab_lcall {u : E} (hu : ‖u‖ = 1) (v : E) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    (∫⁻ z in {z | |⟪u, z⟫| ≤ a}, ENNReal.ofReal (hinge v c z) ∂Λ E) ≤
      ENNReal.ofReal (4 * ‖v‖ ^ 2 * a / c) := by
  by_cases hv : v = 0
  · simp [hv, hinge, max_eq_right (neg_nonpos.mpr hc.le)]
  obtain ⟨w, hw, he⟩ := project hu v (fun p =>
    if |p.1| ≤ a then ENNReal.ofReal (max (p.2 - c) 0) else 0)
    (Measurable.ite (measurableSet_le (by fun_prop) measurable_const) (by fun_prop) measurable_const)
  rw [← lintegral_indicator (measurableSet_le (by fun_prop) measurable_const)]
  let r := c / ‖v‖
  have hb := plane_bound w ha (r := r) (by unfold r; positivity)
  rw [hw, show ‖v‖*r = c by unfold r; field_simp,
    show 4 * ‖v‖ * a / r = 4 * ‖v‖ ^ 2 * a / c by unfold r; field_simp,
    ← he] at hb
  simpa only [indicator, mem_ofPred, hinge] using hb

public theorem slab_calls {u : E} (hu : u ≠ 0) (a : ℝ) :
    Calls ((Λ E).restrict {z | |⟪u, z⟫| ≤ a}) := by
  intro v c hc
  have hn : 0 < ‖u‖ := by positivity
  have hun : ‖‖u‖⁻¹ • u‖ = 1 := by simp [norm_smul, hu]
  let b := ‖u‖⁻¹ * max a 0
  have h : {z | |⟪u, z⟫| ≤ a} ⊆ {z | |⟪‖u‖⁻¹ • u, z⟫| ≤ b} := by
    intro z hz
    rw [mem_ofPred, real_inner_smul_left, abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left ((mem_ofPred.mp hz).trans (le_max_left _ _)) (by positivity)
  apply IntegrableOn.mono_set _ h
  refine ⟨(continuous_hinge ..).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (by exact ae_of_all _ (hinge_nonneg v c))]
  exact (slab_lcall hun v (by unfold b; positivity) hc).trans_lt ENNReal.ofReal_lt_top

end OAI.NumberTheory.Langlands.Bose
