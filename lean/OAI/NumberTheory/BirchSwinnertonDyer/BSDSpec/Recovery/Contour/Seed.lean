module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour.Arch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Interpolation.Inversion

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour

open MeasureTheory Complex Filter Set Fan
open scoped Real Topology

open scoped ComplexConjugate

def seed (z : ℂ) := K z / κ

theorem K_axis (v : ℝ) :
    K (I*v) = Real.exp (-Real.cosh (π*v)-v^2) := by
  rw [K, ofReal_exp]; congr 1
  rw [show (π:ℂ)*(I*v) = ((π*v : ℝ):ℂ)*I by push_cast; ring, cos_mul_I,
    ofReal_sub, ofReal_neg, ofReal_cosh, ofReal_pow, mul_pow, I_sq]
  ring

theorem K_flip (z : ℂ) : K (-z) = K z := by simp [K]

theorem K_norm {z} (hz : |z.re| ≤ 1/2) :
    ‖K z‖ ≤ Real.exp (1/4-z.im^2) := by
  have ht : |π*z.re| ≤ π/2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
  have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (abs_le.mp ht).1 (abs_le.mp ht).2
  rw [K, norm_exp, Real.exp_le_exp, sq]
  have cr (w : ℂ) : (cos w).re = Real.cos w.re * Real.cosh w.im := by
    conv_lhs => rw [← re_add_im w, cos_add_mul_I, ← ofReal_cos, ← ofReal_cosh, ← ofReal_sin, ← ofReal_sinh]
    simp [-ofReal_cos]
  simp [cr]
  nlinarith [Real.cosh_pos (π*z.im), (abs_le.mp hz).1, (abs_le.mp hz).2]

theorem K_decay {z} (hz : |z.re| ≤ 1/2) :
    ‖K z‖ ≤ Real.exp (3-3*|z.im|) := by
  refine (K_norm hz).trans (Real.exp_le_exp.mpr ?_)
  nlinarith [sq_nonneg (|z.im|-3/2), sq_abs z.im]

open BSD.P1.Interpolation

theorem back_eq (g) : back g = inverse g := by
  funext x
  simp [back, inverse]

theorem line_of_gaussian {g b t M} (h : StripGaussian b t M g) : Line g := by
  simpa [Line,StripGaussian.K,StripGaussian.vertical] using h.K_integrable h.axis 0 0

theorem diff_K : Differentiable ℂ K := by unfold K; fun_prop

theorem exHi : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
theorem exLo : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]

theorem gaussian_K : StripGaussian (1/2) 0 3 K where
  pos := by norm_num
  nonneg := by norm_num
  analytic z _ := diff_K.analyticAt _
  bound z hz := by
    refine (K_norm hz).trans (le_trans ?_ (mul_le_mul_of_nonneg_right exHi (by positivity)))
    rw [← Real.exp_add, sub_zero, Real.exp_le_exp]; nlinarith

theorem cap_eq : κ = (∫ v : ℝ, ‖K (I*v)‖) / (2*π) := by
  simp only [κ, back, K_axis, ofReal_zero, mul_zero, exp_zero,one_mul,
    integral_complex_ofReal, norm_real, Real.norm_eq_abs, Real.abs_exp]
  rw [← ofReal_ofNat, ← ofReal_mul, ← ofReal_div,ofReal_re]

theorem cap_ge : 1/1000 ≤ κ := by
  have hn (v) (hv : v ∈ Icc (0:ℝ) (1/4)) : 1/27 ≤ ‖K (I*v)‖ := by
    rw [K_axis, norm_real, Real.norm_of_nonneg (by positivity)]
    have he := pow_le_pow_left₀ (Real.exp_pos 1).le exHi 3
    rw [← Real.exp_nat_mul] at he; norm_num at he
    have hl : Real.exp (π*v) ≤ 3 :=
      (Real.exp_le_exp.mpr (by nlinarith [Real.pi_le_four, hv.1, hv.2])).trans exHi
    have hr : Real.exp (-(π*v)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg Real.pi_pos.le hv.1))
    rw [one_div]
    refine (inv_anti₀ (by positivity) he).trans ?_
    rw [← Real.exp_neg, Real.exp_le_exp, Real.cosh_eq]
    nlinarith [hv.1,hv.2]
  have hi := (Integrable.norm (line_of_gaussian gaussian_K))
  rw [cap_eq, le_div_iff₀ (by positivity)]
  refine le_trans ?_ ((setIntegral_mono_on (integrable_const _) hi.integrableOn
    measurableSet_Icc hn).trans (setIntegral_le_integral hi (ae_of_all _ fun _ => norm_nonneg _)))
  simp
  linarith [Real.pi_le_four]

theorem cap_pos : 0 < κ := lt_of_lt_of_le (by norm_num) cap_ge
theorem cap_inv : κ⁻¹ ≤ 1000 := (inv_anti₀ (by norm_num) cap_ge).trans (by norm_num)

theorem seed_decay {z} (hz : |z.re| ≤ 1/2) :
    ‖seed z‖ ≤ 27000 * Real.exp (-3*|z.im|) := by
  rw [seed, norm_div, norm_real, Real.norm_of_nonneg cap_pos.le, div_eq_mul_inv]
  refine (mul_le_mul (K_decay hz) cap_inv (inv_nonneg.mpr cap_pos.le) (by positivity)).trans ?_
  have he := pow_le_pow_left₀ (Real.exp_pos 1).le exHi 3
  rw [← Real.exp_nat_mul] at he; norm_num at he
  rw [sub_eq_add_neg, Real.exp_add, neg_mul]
  nlinarith [Real.exp_pos (-(3*|z.im|))]

theorem seed_decay' {z} (hz : |z.re| ≤ 1/2) :
    ‖seed z‖ ≤ 27000 * Real.exp (-|z.im|) := by
  refine (seed_decay hz).trans ?_
  gcongr; linarith [abs_nonneg z.im]

theorem diff_seed : Differentiable ℂ seed := diff_K.div_const _

theorem line_seed : Line seed := Integrable.div_const (line_of_gaussian gaussian_K) _

theorem back_K_neg (s) : back K (-s) = back K s := by
  unfold back
  rw [← integral_neg_eq_self]
  simp [K_flip]

theorem back_K_real (s) : ((back K s).re : ℂ) = back K s := by
  apply conj_eq_iff_re.mp
  conv_rhs => rw [← back_K_neg]
  simp [back, ← integral_conj, K_axis, -ofReal_exp, ← exp_conj, map_ofNat]

theorem back_seed (s) : back seed s = f s := by
  rw [f, ofReal_div, back_K_real]
  simp only [back, seed, ← mul_div_assoc, integral_div]
  ring

theorem f_neg (s) : f (-s) = f s := by simp [f, back_K_neg]

theorem f_cont : Continuous f := by
  have hb : Continuous (back K) := back_eq K ▸ gaussian_K.smooth.continuous
  exact (continuous_re.comp hb).div_const _

theorem f_abs (s) : |f s| ≤ 1 := by
  rw [f, abs_div, abs_of_pos cap_pos, div_le_one cap_pos]
  refine (abs_re_le_norm _).trans ?_
  rw [back,norm_div,cap_eq]
  simp only [norm_mul, norm_ofNat, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  gcongr
  exact (norm_integral_le_integral_norm _).trans (by simp [norm_exp])

theorem f_decay (s) : |f s| ≤ 27000 * Real.exp (-|s| / 2) := by
  have h := gaussian_K.iterated_bound (le_refl 0) s
  norm_num [StripGaussian.cost, ← back_eq] at h
  have he : Real.exp (1/2) ≤ 3 :=
    (Real.exp_le_exp.mpr (by norm_num)).trans exHi
  rw [neg_div, show |s|/2 = 1/2*|s| by ring, Real.exp_neg, ← div_eq_mul_inv,
    le_div_iff₀' (by positivity), f, abs_div, abs_of_pos cap_pos, ← mul_div_assoc,
    div_le_iff₀ cap_pos]
  refine le_trans ((mul_le_mul_of_nonneg_left (abs_re_le_norm _) (by positivity)).trans h) ?_
  linarith [cap_ge]

open scoped ComplexOrder

private theorem beams_pos (B : ℝ) (p : ℕ) {h : ℂ → ℂ}
    (hh : ∀ v : ℝ, 0 ≤ h (I*v)) (v : ℝ) : 0 ≤ beams B p h (I*v) := by
  induction p generalizing v with
  | zero => exact hh v
  | succ p ih =>
    change 0 ≤ (fan _ 0)^[p+1] h (I*v)
    rw [Function.iterate_succ_apply', fan]
    simp only [ofReal_zero, mul_zero, exp_zero,one_mul, ← mul_add, ← ofReal_add]
    rw [intervalIntegral.integral_of_le zero_le_one]; exact integral_nonneg fun _ => ih _

theorem maps_impl : MapFacts where
  f_cont := f_cont
  f_abs := f_abs
  f_neg := f_neg
  f_zero := div_self cap_pos.ne'
  beams_pos B p v := by
    have h : 0 ≤ kernel B (beams B p) v := by
      refine beams_pos _ _ (beams_pos _ _ (fun t => ?_)) _
      rw [K_axis, ← ofReal_div]
      exact ⟨div_nonneg (Real.exp_pos _).le cap_pos.le, rfl⟩
    exact ⟨h.1,h.2.symm⟩
  gamma_lower := gamma_lower

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Contour
