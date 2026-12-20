module
public import OAI.NumberTheory.HeckeWeil.Prism.Pupil.Occupation
public import OAI.NumberTheory.HeckeWeil.Prism.Pupil.Growth
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Axis mass by FTC

As for OAI.NumberTheory.ExtendedRiemannHypothesis BoseMeasure, with caps and scales.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped Classical
namespace OAI.NumberTheory.HeckeWeil.Prism

namespace Pupil

open MeasureTheory Real T OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace ENNReal

/-- Axis density. -/
def column (q : ℕ) (s a : ℝ) : ℝ :=
  if s = 0 then a⁻¹ ^ 2 else s ^ 2 * occVar q (s * a)

variable {q : ℕ} {s a x : ℝ}

theorem column_d (q) (hs : 0 ≤ s) (hx : 0 < x) :
    HasDerivAt (fun x => -column q s x) (2 * π * x * scaled q s x) x := by
  rcases hs.eq_or_lt with rfl | hs
  · simp only [column, scaled, ite_true, starBeta]
    convert! (((hasDerivAt_id' x).inv hx.ne').fun_pow 2).fun_neg using 1
    dsimp
    field_simp
  · simp only [column, scaled, ite_eq_right hs.ne']
    convert! (((var_d q (mul_pos hs hx)).comp x
      ((hasDerivAt_id' x).const_mul s)).const_mul (s ^ 2)).fun_neg using 1
    ring

theorem column_top (q) (hs : 0 ≤ s) : Tendsto (fun x => column q s x) atTop (𝓝 0) := by
  rcases hs.eq_or_lt with rfl | hs
  · simpa [column] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
  · simpa [column, hs.ne'] using
      ((var_top q).comp (tendsto_id.const_mul_atTop hs)).const_mul (s ^ 2)

theorem column_cont (h : Range q s a) : ContinuousOn (fun x => column q s x) (Ici a) := by
  rcases h with ⟨hs, h⟩ | ⟨rfl, ha⟩
  · simp only [column, ite_eq_right hs.ne']
    exact continuousOn_const.mul ((var_cont q).comp' (by fun_prop)
      (fun _ le => (h.mono le).mul hs))
  · simp only [column, ite_true]
    fun_prop (disch := intro x hx; exact (ha.trans_le hx).ne')

/-- Site radius for plane radius `x`. -/
def radius (a x : ℝ) : ℝ := √(a ^ 2 + x ^ 2)

theorem radial (f : ℝ → ℝ) :
    (∫ z : Plane, f ‖z‖) = ∫ x in Ioi 0, (2 * π) * (x * f x) := by
  have d : Module.finrank ℝ Plane = 2 := by simp [Plane]
  have v : (volume : Measure Plane).real (Metric.ball 0 1) = π := by
    rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_even (k := 1) d]
    simp [pi_pos.le]
  rw [integral_fun_norm_addHaar volume f, d, v, integral_const_mul]
  simp [smul_eq_mul, mul_assoc]

theorem slice_radial (q s a z) :
    slice q s a z = scaled q s (radius a ‖z‖) := by
  simp [slice, kernel, WithLp.prod_norm_eq_of_L2, radius]

/-- Mass of a plane slice equals the column value. -/
theorem axis_integral (h : Range q s a) :
    (∫ z, slice q s a z) = column q s a := by
  have ⟨hs, ha⟩ : 0 ≤ s ∧ 0 ≤ a := h.elim
    (fun ⟨t, x⟩ => ⟨t.le, x.nonneg⟩) (fun ⟨t, x⟩ => ⟨t.ge, x.le⟩)
  simp_rw [slice_radial]
  rw [radial (fun x => scaled q s (radius a x))]
  have c : Continuous (fun x => -column q s (radius a x)) :=
    ((column_cont h).comp_continuous (by fun_prop)
      (fun x => Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _)))).neg
  have t : Tendsto (radius a) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _
      (tendsto_pow_atTop (by decide)))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg c.continuousWithinAt _ _
      ((column_top q hs).comp t).neg]
  · simp [radius, sqrt_sq ha]
  · intro x (hx : 0 < x)
    have r : 0 < a ^ 2 + x ^ 2 := by positivity
    convert! (column_d q hs (sqrt_pos_of_pos r)).comp x
      ((((hasDerivAt_id' x).fun_pow 2).const_add (a ^ 2)).sqrt r.ne') using 1
    dsimp [radius]; field_simp
  · intro x (hx : 0 < x)
    exact mul_nonneg (by positivity) (mul_nonneg hx.le (scaled_nonneg ..))

theorem range_mass (h : Range q s a) :
    (lens q s a).real univ = column q s a := by
  have e := density_integral (μ := volume) (measurable_slice q s a)
    (slice_nonneg q s a) (fun _ => 1)
  simpa [lens, axis_integral h] using e

theorem lens_mass (h : scope q s a) :
    (lens q s a).real univ = if s = 0 then a⁻¹ ^ 2 else s ^ 2 * occVar q (s * a) :=
  range_mass (range_scope h)

theorem axis_lintegral (h : Safe q a) :
    (∫⁻ z, ENNReal.ofReal (slice q 1 a z)) = ENNReal.ofReal (occVar q a) := by
  have hr : Range q 1 a := .inl ⟨one_pos, h⟩
  have := lens_finite' hr
  have e : lens q 1 a univ = ENNReal.ofReal (column q 1 a) := by
    rw [← range_mass hr, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simpa [lens, column] using e

end Pupil
end OAI.NumberTheory.HeckeWeil.Prism
