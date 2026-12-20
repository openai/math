module
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Momentum

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Wind

open MeasureTheory Set OAI.NumberTheory.RankCircuits.Momentum
open scoped ENNReal

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
@[fun_prop] theorem measurable_slope : Measurable (slope (ι := ι)) := by
  unfold slope; fun_prop

private abbrev split :=
  (MeasurableEquiv.piOptionEquivProd (fun _ : Option ι => ℝ)).symm

private theorem split_pos {f : Mom ι → ℝ≥0∞} (hf : Measurable f)
    (h : ∀ p : Mom ι, p none ≤ 0 → f p = 0) :
    ∫⁻ p, f p = ∫⁻ r in Ioi 0, ∫⁻ x, f (split (x,r)) := by
  have e : Measure.map split (volume.prod volume) = (volume : Measure (Mom ι)) :=
    Measure.pi_map_piOptionEquivProd (β := fun _ : Option ι => ℝ) (fun _ => volume)
  rw [← e, lintegral_map hf (by fun_prop),
    lintegral_prod_symm _ (by fun_prop), ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun r => ?_
  by_cases hr : 0 < r
  · rw [indicator_of_mem (mem_Ioi.mpr hr)]
  · rw [indicator_of_notMem (show r ∉ Ioi 0 from hr)]
    exact (lintegral_congr (fun _ => h _ (not_lt.mp hr))).trans lintegral_zero

private theorem key {r : ℝ} (hr : 0 < r) (x : Slope ι) :
    dens ι (radius (dir x)) * (r^2)⁻¹ =
      dens ι (radius (r • dir x)) * r ^ Fintype.card ι := by
  simp [dens, dim, radius_smul, abs_of_pos hr, mul_pow, pow_succ]
  have : 0 < radius (dir x) := zero_lt_one.trans_le (one_le_radius_dir _)
  field_simp

/-- Positive vertical half: momentum is `dr/r²` times angular. -/
theorem lambda_polar {f : Mom ι → ℝ≥0∞} (hf : Measurable f)
    (h : ∀ p : Mom ι, p none ≤ 0 → f p = 0) :
    ∫⁻ p, f (mom ι p) ∂Λ (Space ι) =
      ∫⁻ r in Ioi (0:ℝ), ∫⁻ x, ENNReal.ofReal ((r^2)⁻¹) * f (r • dir x) ∂angular ι := by
  rw [lambda_density hf (h 0 le_rfl), split_pos (by fun_prop) (by
    intro p hp
    rw [h p hp, mul_zero])]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  change 0 < r at hr
  let g (x : Slope ι) := ENNReal.ofReal (dens ι (radius (split (x,r)))) * f (split (x,r))
  have mg : Measurable g := by unfold g; fun_prop
  trans ∫⁻ x, ENNReal.ofReal (r ^ Fintype.card ι) * g (r • x)
  · rw [lintegral_const_mul _ (by fun_prop), ← lintegral_map mg
        (show Measurable (fun x : Slope ι => r • x) by fun_prop),
      Measure.map_addHaar_smul _ hr.ne', lintegral_smul_measure, smul_eq_mul,
      show Module.finrank ℝ (Slope ι) = Fintype.card ι by simp [Slope],
      abs_of_pos (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

  · rw [angular, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    refine lintegral_congr fun x => ?_
    have pack : split (r • x, r) = r • dir x := by
      ext (_|i)
      · change r = r • (1:ℝ)
        simp
      · rfl
    simp only [g, pack, Pi.mul_apply]
    rw [← mul_assoc, ← mul_assoc (ENNReal.ofReal (dens ι (radius (dir x)))),
        ← ENNReal.ofReal_mul (dens_nonneg _ (radius_nonneg _)), key hr,
        mul_comm _ (r ^ Fintype.card ι), ENNReal.ofReal_mul (by positivity)]

/-- Separable vertical and angular. -/
theorem lambda_mul {f : ℝ → ℝ≥0∞} {g : Slope ι → ℝ≥0∞}
    (hf : Measurable f) (h : ∀ r ≤ 0, f r = 0) (hg : Measurable g) :
    (∫⁻ p, f (mom ι p none) * g (slope (mom ι p)) ∂Λ (Space ι)) =
      (∫⁻ r, ENNReal.ofReal ((r^2)⁻¹) * f r) * ∫⁻ x, g x ∂angular ι := by
  rw [lambda_polar (f := fun p => f (p none) * g (slope p)) (by fun_prop)
      (fun p hp => by rw [h _ hp, zero_mul]),
    ← lintegral_mul_const _ (by fun_prop), ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun r => ?_
  by_cases hr : 0 < r
  · rw [indicator_of_mem (mem_Ioi.mpr hr)]
    simp_rw [slope_smul _ hr.ne', slope_dir]
    simp only [Pi.smul_apply, dir_none, smul_eq_mul, mul_one, ← mul_assoc]
    rw [lintegral_const_mul _ hg]
  · rw [indicator_of_notMem (show r ∉ Ioi 0 from hr), h r (not_lt.mp hr), mul_zero, zero_mul]

end OAI.NumberTheory.EllipticRank.Wind
