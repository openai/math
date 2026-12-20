module

public import OAI.NumberTheory.HeckeWeil.Window.Weight
public import OAI.NumberTheory.HeckeWeil.Window.RayBundle
public import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Angular density for vertical segment

Physical ray coordinates (rx,r), r>0. Gaussian weight times r²
has projected x-density `density/2`; total segment weight 1/2.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Win.Phys

open OAI.NumberTheory.Transcendence.Tensor Set

open MeasureTheory ProbabilityTheory Real

/-- Standard Gaussian density. -/
def rho (z : Plane) : ℝ := exp (-‖z‖ ^ 2 / 2) / (2 * π)

@[fun_prop] lemma measurable_rho : Measurable rho := by unfold rho; fun_prop

lemma rho_pos (z) : 0 < rho z := by unfold rho; positivity

private lemma rho_pair (x y : ℝ) :
    gaussianPDF 0 1 x * gaussianPDF 0 1 y = ENNReal.ofReal (rho !₂[x, y]) := by
  rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..)]
  congr 1
  simp [gaussianPDFReal, rho, plane_norm_sq, add_div, exp_add]
  field_simp
  rw [sq_sqrt (by positivity), sq_sqrt (by positivity), mul_comm]

lemma gaussian_plane :
    stdGaussian Plane = volume.withDensity (fun z => ENNReal.ofReal (rho z)) := by
  have m : MeasurePreserving (fun z : ℝ × ℝ => !₂[z.1, z.2])
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) (stdGaussian Plane) :=
    MeasurePreserving.comp ⟨(PiLp.volume_preserving_toLp _).measurable, map_pi_eq_stdGaussian⟩
      ((measurePreserving_finTwoArrow _).symm _)
  ext s hs
  rw [← m.map_eq, Measure.map_apply m.measurable hs, gaussianReal_of_var_ne_zero _ one_ne_zero,
    prod_withDensity (measurable_gaussianPDF ..) (measurable_gaussianPDF ..),
    withDensity_apply _ (m.measurable hs), withDensity_apply _ hs]
  simp only [rho_pair]
  conv_rhs => rw [← volume_plane.map_eq]
  rw [setLIntegral_map hs measurable_rho.ennreal_ofReal volume_plane.measurable]
  rfl

lemma integrable_rho_iff {f : Orb} :
    Integrable (fun z => rho z * f z) ↔ Integrable f (stdGaussian Plane) := by
  rw [gaussian_plane, integrable_withDensity_iff_integrable_smul'
    measurable_rho.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (rho_pos _).le]

lemma integral_rho (f : Orb) :
    ∫ z, rho z * f z = ∫ z, f z ∂stdGaussian Plane := by
  rw [gaussian_plane, integral_withDensity_eq_integral_toReal_smul
    measurable_rho.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (rho_pos _).le]

lemma norm_ray_sq (r x) : ‖ray r x‖ ^ 2 = (1 + x ^ 2) * r ^ 2 := by
  rw [plane_norm_sq, ray_hor, ray_vert]
  ring

lemma integral_ray_rho (x) :
    ∫ r in Ioi 0, r ^ 3 * rho (ray r x) = density x / 2 := by
  let b := (1 + x ^ 2) / 2
  have hb : 0 < b := by unfold b; positivity
  have e : ∫ r in Ioi 0, r ^ 3 * exp (-b * r ^ 2) = (b ^ 2)⁻¹ * (1 / 2) := by
    have h := integral_rpow_mul_exp_neg_mul_rpow
      (p := 2) (q := 3) (by norm_num) (by norm_num) hb
    norm_num [rpow_neg hb.le, -neg_mul] at h
    exact h
  have he (r) : -‖ray r x‖ ^ 2 / 2 = -b * r ^ 2 := by unfold b; rw [norm_ray_sq]; ring
  simp only [rho, he, ← mul_div_assoc, integral_div, e]
  unfold density b
  field_simp

lemma weight_ray {B} (h : HP B) (hs : ∀ z : Plane, z 1 ≤ 0 → B z = 0) :
    weight B = (∫ x, density x * B (ray 1 x) ^ 2) / 2 := by
  have e := (integrable_integral_pos_ray (f := fun z => rho z * B z ^ 2)
    (measurable_rho.mul (h.continuous.measurable.pow_const 2))
    (integrable_rho_iff.mpr h.integrable_sq) (fun z hz => by simp [hs z hz])).2
  rw [weight, ← integral_rho, e, ← integral_div]
  congr 1
  ext x
  rw [mul_div_right_comm, ← integral_ray_rho, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have e' := h.hom (show 0 < r from hr).le (ray 1 x)
  rw [smul_ray, mul_one] at e'
  simp [e']
  ring

lemma density_pos (x) : 0 < density x := by unfold density; positivity

@[fun_prop] lemma continuous_density : Continuous density := by
  unfold density
  exact continuous_const.div (by fun_prop) (fun x => by positivity)

lemma integral_density : ∫ x, density x = 1 := by
  have := weight_ray seg_hp (fun _ hz => max_eq_right hz)
  rw [weight_seg] at this
  simp [seg] at this
  linarith

lemma integrable_density : Integrable density :=
  of_not_not fun h => one_ne_zero (integral_density.symm.trans (integral_undef h))

end OAI.NumberTheory.HeckeWeil.Win.Phys
