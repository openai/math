module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23.Halves
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Family
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23

open Real MeasureTheory Set BSDSpec.Elliptic _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star

private theorem subst_beta {d : ℝ} (hd : 0 < d) :
    2 * ∫ x in Ioi d, 1 / √(x^3-d^2*x) =
      (∫ t in Ioo (0:ℝ) 1, t^(-3/4:ℝ) * (1-t)^(-1/2:ℝ)) / √d := by
  let f (t : ℝ) := d / √t
  have df : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivWithinAt f (-(d/(2*√t*t))) (Ioo 0 1) t := by
    rintro t ⟨l,u⟩
    apply HasDerivAt.hasDerivWithinAt
    convert! (hasDerivAt_const t d).div (Real.hasDerivAt_sqrt l.ne') (by positivity) using 1
    rw [Real.sq_sqrt l.le]; field_simp; ring
  have inj : InjOn f (Ioo 0 1) := by
    refine StrictAntiOn.injOn ?_
    rintro t ⟨l,u⟩ s ⟨_,_⟩ h
    unfold f; gcongr
  have im : f '' (Ioo 0 1) = Ioi d := by
    ext x
    constructor
    · rintro ⟨t,⟨l,u⟩,rfl⟩
      simpa using div_lt_div_of_pos_left hd (by positivity) (Real.sqrt_lt_sqrt l.le u)
    · rintro (l : d < x)
      have xp := hd.trans l
      have : d/x < 1 := (div_lt_one xp).mpr l
      refine ⟨(d/x)^2,⟨by positivity,pow_lt_one₀ (by positivity) this (by decide)⟩,?_⟩
      unfold f
      rw [Real.sqrt_sq (by positivity)]
      field_simp
  rw [← im, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo df inj,
    ← integral_const_mul, ← integral_div]
  apply setIntegral_congr_fun measurableSet_Ioo
  rintro t ⟨l,u⟩
  dsimp only
  rw [smul_eq_mul,abs_neg,abs_of_pos (by positivity)]
  have tu : 0 < 1-t := by linarith
  have e : (f t)^3 - d^2*f t = d^3*(1-t)/(√t)^3 := by
    unfold f
    field_simp
    rw [Real.sq_sqrt l.le]
  rw [e]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  simp only [mul_pow,div_pow,Real.sq_sqrt (show 0 ≤ d^3*(1-t)/(√t)^3 by positivity),
    Real.sq_sqrt hd.le]
  rw [← Real.rpow_mul_natCast l.le, ← Real.rpow_mul_natCast tu.le]
  rw [show (-3/4:ℝ)*↑(2:ℕ)=-(1/2*↑(3:ℕ)) by norm_num, Real.rpow_neg l.le,
      Real.rpow_mul_natCast l.le, ← Real.sqrt_eq_rpow,
      show (-1/2:ℝ)*↑(2:ℕ) = -1 by norm_num, Real.rpow_neg_one]
  field_simp
  rw [show 4 = 2*2 by decide, pow_mul, Real.sq_sqrt l.le]

private theorem gamma :
    ∫ t in Ioo (0:ℝ) 1, t^(-3/4:ℝ) * (1-t)^(-1/2:ℝ) =
      Real.Gamma (1/4)^2 / √(2*π) := by
  trans Real.Gamma (1/4) * Real.Gamma (1/2) / Real.Gamma (1/4+1/2)
  · apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, Complex.ofReal_div,Complex.ofReal_mul,
      ← Complex.Gamma_ofReal,← Complex.Gamma_ofReal,← Complex.Gamma_ofReal,Complex.ofReal_add,
      ← Complex.betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) (by norm_num),
      Complex.betaIntegral, intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    rintro t ⟨l,u⟩
    dsimp only
    rw [Complex.ofReal_mul, Complex.ofReal_cpow l.le, Complex.ofReal_cpow (by linarith)]
    push_cast
    ring_nf
  · rw [show (1/4:ℝ)+1/2=1-1/4 by norm_num, Real.Gamma_one_half_eq, Real.sqrt_mul (by norm_num)]
    have := Real.Gamma_pos_of_pos (show 0 < (1:ℝ)-1/4 by norm_num)
    have e := Real.Gamma_mul_Gamma_one_sub (1/4)
    rw [← div_eq_mul_one_div,sin_pi_div_four] at e
    have e' : Real.Gamma (1/4) * Real.Gamma (1-1/4) = π * √2 := by
      rw [e]; field_simp; rw [Real.sq_sqrt (by norm_num)]
    field_simp
    rw [Real.sq_sqrt pi_pos.le]
    rw [← e', show ((4:ℝ)-1)/4 = 1-1/4 by norm_num]

private theorem rough {d : ℝ} (hd : 0 < d)
    (i : IntegrableOn (fun x => 1 / √(x^3-d^2*x)) (Ioi d)) :
    4 / √d < 2 * ∫ x in Ioi d, 1 / √(x^3-d^2*x) := by
  have h : (-3/2:ℝ) < -1 := by norm_num
  have j := integrableOn_Ioi_rpow_of_lt h hd
  have lt : ∀ᵐ x ∂volume.restrict (Ioi d), x^(-3/2:ℝ) < 1 / √(x^3-d^2*x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (l : d < x)
    have xp := hd.trans l
    have : 0 < x^3-d^2*x := by rw [pow_succ,← sub_mul]; exact mul_pos (by nlinarith) xp
    rw [show (-3/2:ℝ) = -(↑(3:ℕ)*(1/2)) by norm_num, Real.rpow_neg xp.le,
      Real.rpow_natCast_mul xp.le, ← Real.sqrt_eq_rpow, ← one_div]
    exact one_div_lt_one_div_of_lt (by positivity) (Real.sqrt_lt_sqrt this.le (sub_lt_self _ (by positivity)))
  have : (ae (volume.restrict (Ioi d))).NeBot := ae_restrict_neBot.mpr (by simp)
  have le := lt.mono fun x hx => hx.le
  have b := lt_of_le_of_ne (integral_mono_ae j i le) (fun e => by
    obtain ⟨_,l,q⟩ := (lt.and ((integral_eq_iff_of_ae_le j i le).mp e)).exists; exact l.ne q)
  rw [integral_Ioi_rpow_of_lt h hd, show (-3/2:ℝ)+1 = -(1/2) by norm_num, Real.rpow_neg hd.le,
    ← Real.sqrt_eq_rpow] at b
  rw [div_eq_mul_inv]; linarith

theorem period_beta {d : ℕ} [NeZero d] (m : BSDSpec.Elliptic.Minimal (W d)) :
    4 / √(d:ℝ) < (E d).period ∧
    (E d).period = (Real.Gamma (1/4)^2 / √(2*π)) / √(d:ℝ) := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  have r : ∀ x, radicand (W d) x = 4 * (x^3 - (d:ℝ)^2*x) := by
    intro x
    simp [radicand, WeierstrassCurve.baseChange,sub_eq_add_neg]
  obtain ⟨i,e⟩ := (halves (neg_lt_zero.mpr hd) hd m (R := fun x => x^3-(d:ℝ)^2*x)
    r (fun x => by ring)).2
  change (E d).period = _ at e
  rw [e]
  exact ⟨rough hd i, by rw [subst_beta hd, gamma]⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CM23
