module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1

open MeasureTheory Set Filter Complex
open scoped Topology

/-- Kernel representing the oscillation of the gamma multiplier, with
subtraction at argument `2`. -/
@[expose] public def gammaNoise (z : ℂ) (t : ℝ) : ℂ :=
  (exp (-2 * t) - exp (-z * t)) / (1 - exp (-2 * t))

/-! ## Comparison kernel: Frullani's formula -/

private def fr (w z : ℂ) (t : ℝ) : ℂ :=
  (exp (-w * t) - exp (-z * t)) / t

private theorem exp_le {δ t : ℝ} (ht : 0 < t) {z : ℂ} (hz : δ ≤ z.re) :
    ‖exp (-z * t)‖ ≤ Real.exp (-δ * t) := by
  simp only [norm_exp, mul_re, ofReal_re, neg_re, ofReal_im, mul_zero, sub_zero]
  gcongr

private theorem deriv_fr (w z : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y => fr w y t) (exp (-z * t)) z := by
  have hne : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  unfold fr
  convert! (((hasDerivAt_id' z).neg.mul_const (t : ℂ)).cexp.const_sub _).div_const (t : ℂ)
    using 1
  simp only [Pi.neg_apply]
  field_simp

private theorem fr_le {δ : ℝ} {w z : ℂ} (hw : δ ≤ w.re) (hz : δ ≤ z.re)
    {t : ℝ} (ht : 0 < t) :
    ‖fr w z t‖ ≤ ‖z - w‖ * Real.exp (-δ * t) := by
  have hc : Convex ℝ {y : ℂ | δ ≤ y.re} :=
    convex_halfSpace_ge reLm.isLinear _
  simpa only [show fr w w t = 0 by simp [fr], sub_zero, mul_comm] using
    hc.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (deriv_fr w y ht).hasDerivWithinAt)
      (fun _ hy => exp_le ht hy) hw hz

private theorem fr_meas (w z : ℂ) : Measurable (fr w z) := by unfold fr; fun_prop

private theorem fr_int {w z : ℂ} (hw : 0 < w.re) (hz : 0 < z.re) :
    Integrable (fr w z) (volume.restrict (Ioi 0)) :=
  ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr <| lt_min hw hz) 0).integrable.const_mul _).mono'
    (fr_meas ..).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ h => fr_le (min_le_left ..) (min_le_right ..) h)

private theorem integral_fr {w z : ℂ} (hw : 0 < w.re) (hz : 0 < z.re) :
    (∫ t : ℝ in Ioi 0, fr w z t) = log z - log w := by
  let F y := ∫ t : ℝ in Ioi 0, fr w y t
  have op (a : ℝ) : IsOpen {y : ℂ | a < y.re} := continuous_re.isOpen_preimage _ isOpen_Ioi
  have hF (y : ℂ) (hy : 0 < y.re) : HasDerivAt F y⁻¹ y := by
    have e : (∫ t : ℝ in Ioi 0, exp (-y * t)) = y⁻¹ := by
      rw [integral_exp_mul_complex_Ioi (by simpa using hy)]
      simp
    rw [← e]
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fr w)
      ((op _).mem_nhds (half_lt_self hy))
      (Eventually.of_forall fun _ => (fr_meas ..).aestronglyMeasurable)
      (fr_int hw hy) (F' := fun u t => exp (-u * t)) (by fun_prop)
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht _ hu => exp_le ht (le_of_lt hu))
      (integrableOn_exp_mul_Ioi (by linarith) 0)
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht u _ => deriv_fr w u ht)).2
  have hG (y : ℂ) (hy : 0 < y.re) : HasDerivAt (fun u => log u - log w) y⁻¹ y :=
    (hasDerivAt_log (Or.inl hy)).sub_const _
  exact (op 0).eqOn_of_deriv_eq (convex_halfSpace_gt reLm.isLinear _).isPreconnected
    (fun y hy => (hF y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hG y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hF y hy).deriv.trans (hG y hy).deriv.symm)
    hw (by simp [F, fr]) hz

private theorem fr_norm_majorant {δ : ℝ} {w z : ℂ}
    (hw : δ ≤ w.re) (hz : δ ≤ z.re) {D : ℝ} (hD : ‖z - w‖ ≤ D)
    {t : ℝ} (ht : 0 < t) :
    ‖fr w z t‖ ≤ 3 * (fr δ (δ + D) t).re := by
  have hD0 : 0 ≤ D := (norm_nonneg _).trans hD
  let u := D * t
  have hu : 0 ≤ u := mul_nonneg hD0 ht.le
  have h1 := (fr_le hw hz ht).trans (mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le)
  have h2 : ‖fr w z t‖ * t ≤ 2 * Real.exp (-δ * t) := by
    rw [fr, norm_div, norm_real, Real.norm_of_nonneg ht.le, div_mul_cancel₀ _ ht.ne', two_mul]
    exact (norm_sub_le ..).trans (add_le_add (exp_le ht hw) (exp_le ht hz))
  have h3 : u ≤ (u + 1) * (1 - Real.exp (-u)) := by
    rw [mul_sub, mul_one, Real.exp_neg]
    linarith [show (u + 1) * (Real.exp u)⁻¹ ≤ 1 by
      rw [← div_eq_mul_inv]
      exact (div_le_one (Real.exp_pos _)).mpr (Real.add_one_le_exp u)]
  have e : fr δ (δ + D) t = (((1 - Real.exp (-u)) * Real.exp (-δ * t) / t : ℝ) : ℂ) := by
    dsimp [u, fr]
    push_cast
    rw [show -(δ + D : ℂ) * t = -(D * (t : ℂ)) + (-δ : ℂ) * t by ring, exp_add]
    ring
  rw [e, ofReal_re, ← mul_div_assoc, le_div_iff₀ ht]
  apply le_of_mul_le_mul_left _ (show 0 < u + 1 by positivity)
  calc
    _ ≤ 3 * u * Real.exp (-δ * t) := by
      linear_combination t * h1 + u * h2
    _ ≤ _ := by linear_combination 3 * Real.exp (-δ * t) * h3

private theorem integral_norm_fr_le {δ : ℝ} {w z : ℂ} (hδ : 0 < δ)
    (hw : δ ≤ w.re) (hz : δ ≤ z.re) {D : ℝ} (hD : ‖z - w‖ ≤ D) :
    (∫ t : ℝ in Ioi 0, ‖fr w z t‖) ≤ 3 * (Real.log (δ + D) - Real.log δ) := by
  have hD0 : 0 ≤ D := (norm_nonneg _).trans hD
  have h1 : 0 < (δ : ℂ).re := hδ
  have h2 : 0 < (δ + D : ℂ).re := by simpa using add_pos_of_pos_of_nonneg hδ hD0
  refine (integral_mono_ae (fr_int (hδ.trans_le hw) (hδ.trans_le hz)).norm
    ((fr_int h1 h2).re.const_mul _)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ => fr_norm_majorant hw hz hD)).trans ?_
  rw [integral_const_mul, integral_re (fr_int h1 h2), integral_fr h1 h2,
    ← ofReal_add, ← ofReal_log hδ.le, ← ofReal_log (by positivity),
    ← ofReal_sub]
  exact le_rfl

/-! ## Comparison to gamma kernel -/

public theorem gammaNoise_measurable : Measurable (Function.uncurry gammaNoise) := by
  unfold Function.uncurry gammaNoise
  fun_prop

private theorem inv_bound {x : ℝ} (hx : 0 < x) :
    |1 / (1 - Real.exp (-x)) - 1 / x| ≤ 1 := by
  have p : 0 < 1 - Real.exp (-x) := by simpa using hx
  rw [div_sub_div _ _ p.ne' hx.ne', abs_div, abs_of_pos (mul_pos p hx),
    div_le_one (mul_pos p hx)]
  have hn : 0 ≤ 1 * x - (1 - Real.exp (-x)) * 1 := by
    linarith [Real.add_one_le_exp (-x)]
  rw [abs_of_nonneg hn]
  have e := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at e
  linarith

private theorem kernel_error {δ : ℝ} (hδ : δ ≤ 2) {z : ℂ} (hz : δ ≤ z.re)
    {t : ℝ} (ht : 0 < t) :
    ‖2 * gammaNoise z t - fr 2 z t‖ ≤ 4 * Real.exp (-δ * t) := by
  have e : 2 * gammaNoise z t - fr 2 z t =
      2 * (exp (-2 * t) - exp (-z * t)) *
      ((1 / (1 - Real.exp (-(2*t))) - 1 / (2*t) : ℝ) : ℂ) := by
    unfold gammaNoise fr
    push_cast
    rw [← neg_mul]
    rw [← div_div]
    ring
  rw [e, norm_mul, norm_mul, norm_real, Real.norm_eq_abs, norm_ofNat]
  calc
    _ ≤ 2 * (Real.exp (-δ * t) + Real.exp (-δ * t)) * 1 := by
      gcongr
      · exact (norm_sub_le ..).trans (add_le_add (exp_le ht (by simpa using hδ)) (exp_le ht hz))
      · exact inv_bound (by positivity)
    _ = _ := by ring

private theorem kernel_le {δ : ℝ} (hδ : δ ≤ 2) {z : ℂ} (hz : δ ≤ z.re)
    {t : ℝ} (ht : 0 < t) :
    ‖gammaNoise z t‖ ≤ 4 * Real.exp (-δ * t) + ‖fr 2 z t‖ := by
  have h := norm_add_le (2 * gammaNoise z t - fr 2 z t) (fr 2 z t)
  rw [sub_add_cancel, norm_mul, norm_ofNat] at h
  linarith [kernel_error hδ hz ht, norm_nonneg (gammaNoise z t)]

public theorem integrableOn_gammaNoise {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (gammaNoise z) (Ioi 0) := by
  have hm : Measurable (gammaNoise z) := by unfold gammaNoise; fun_prop
  exact (((integrableOn_exp_mul_Ioi
    (neg_lt_zero.mpr <| lt_min (by norm_num : (0 : ℝ) < 2) hz) 0).integrable.const_mul
    4).add (fr_int (by norm_num : 0 < (2 : ℂ).re) hz).norm).mono' hm.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ =>
      kernel_le (min_le_left ..) (min_le_right ..))

/-! ## Gauss-type integral from the beta integral -/

private theorem half_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < (z / 2).re := by
  simpa using half_pos hz

private theorem one_sub_exp_pos {t : ℝ} (ht : 0 < t) : 0 < 1 - Real.exp (-2 * t) := by
  simpa using show -2 * t < 0 by linarith

private theorem beta_sub {z : ℂ} (hz : 0 < z.re) {h : ℝ} (hh : 0 < h) :
    betaIntegral 1 h - betaIntegral (z / 2) h =
      ∫ t : ℝ in Ioi 0, (2 * gammaNoise z t) * (((1 - Real.exp (-2 * t)) ^ h : ℝ) : ℂ) := by
  have hh' : 0 < (h : ℂ).re := hh
  rw [betaIntegral, betaIntegral, ← intervalIntegral.integral_sub
    (betaIntegral_convergent (by simp) hh') (betaIntegral_convergent (half_re_pos hz) hh'),
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  let f (t : ℝ) := Real.exp (-2 * t)
  have him : f '' Ioi 0 = Ioo 0 1 := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨Real.exp_pos _, sub_pos.mp (one_sub_exp_pos ht)⟩
    · rintro ⟨hy, hy1⟩
      refine ⟨-Real.log y / 2, half_pos (neg_pos.mpr (Real.log_neg hy hy1)), ?_⟩
      unfold f
      rw [show -2 * (-Real.log y / 2) = Real.log y by ring, Real.exp_log hy]
  have hinj : InjOn f (Ioi 0) := by intro x _ y _; simp [f]
  rw [← him, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (f' := fun t => f t * (-2)) _ hinj]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ft : 0 < f t := Real.exp_pos _
    have ft' : 0 < 1 - f t := one_sub_exp_pos ht
    have hn : (f t : ℂ) ≠ 0 := by exact_mod_cast ft.ne'
    have hn' : 1 - (f t : ℂ) ≠ 0 := by exact_mod_cast ft'.ne'
    have e1 : (f t : ℂ) ^ (z / 2) = exp (-z * t) := by
      rw [cpow_def_of_ne_zero hn, ← ofReal_log ft.le]
      simp only [f, Real.log_exp]
      push_cast
      congr 1
      ring
    dsimp only
    rw [real_smul, abs_of_neg (mul_neg_of_pos_of_neg ft (by norm_num)), sub_self, cpow_zero,
      cpow_sub _ _ hn', cpow_sub _ _ hn, e1, cpow_one, cpow_one,
      ofReal_cpow ft'.le, gammaNoise,
      ← show (f t : ℂ) = exp (-2 * t) by unfold f; push_cast; rfl]
    push_cast
    field_simp
  · intro t _
    exact ((by simpa [f] using (((hasDerivAt_id' t).const_mul (-2)).exp)) :
      HasDerivAt f (f t * (-2)) t).hasDerivWithinAt

private theorem beta_tendsto_integral {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun h : ℝ => betaIntegral 1 h - betaIntegral (z / 2) h) (𝓝[>] 0)
      (𝓝 (2 * ∫ t : ℝ in Ioi 0, gammaNoise z t)) := by
  rw [← integral_const_mul]
  refine Tendsto.congr' (EventuallyEq.symm <|
    eventually_nhdsWithin_of_forall fun _ hh => beta_sub hz hh) ?_
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    ((integrableOn_gammaNoise hz).integrable.const_mul 2).norm ?_
  · exact Eventually.of_forall fun h => by unfold gammaNoise; fun_prop
  · filter_upwards [self_mem_nhdsWithin] with h hh
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (one_sub_exp_pos ht).le _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one (one_sub_exp_pos ht).le
      (sub_le_self _ (Real.exp_pos _).le) (le_of_lt hh))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have h : ContinuousAt (fun x : ℝ => (1 - Real.exp (-2 * t)) ^ x) 0 :=
      continuousAt_const.rpow continuousAt_id (Or.inl (one_sub_exp_pos ht).ne')
    simpa [Function.comp_def] using (continuous_ofReal.continuousAt.comp h).tendsto.mono_left
      (show 𝓝[>] 0 ≤ _ from nhdsWithin_le_nhds) |>.const_mul (2 * gammaNoise z t)

private theorem diff_gamma {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ Gamma z := by
  apply differentiableAt_Gamma
  rintro m rfl
  simp at hz
  exact not_lt_of_ge (Nat.cast_nonneg _) hz

private theorem gamma_sub_beta_tendsto {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun h : ℝ => Gamma h - betaIntegral z h) (𝓝[>] 0) (𝓝 (logDeriv Gamma z)) := by
  have p : Tendsto (ofReal : ℝ → ℂ) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using (continuous_ofReal.tendsto 0).mono_left (show 𝓝[>] 0 ≤ _ from nhdsWithin_le_nhds)
    · exact eventually_nhdsWithin_of_forall fun x hx => ofReal_ne_zero.mpr (ne_of_gt hx)
  have c : Tendsto (fun h => Gamma (z + h)) (𝓝[≠] 0) (𝓝 (Gamma z)) :=
    (diff_gamma hz).continuousAt.tendsto.comp
      (by simpa using (tendsto_id'.mpr (show 𝓝[≠] (0 : ℂ) ≤ _ from nhdsWithin_le_nhds)).const_add z)
  rw [logDeriv_apply, ← one_mul (_ / _)]
  refine ((tendsto_self_mul_Gamma_nhds_zero.mul
    ((diff_gamma hz).hasDerivAt.tendsto_slope_zero.div c (Gamma_ne_zero_of_re_pos hz))).comp p).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : 0 < (h : ℂ).re := hh
  have hn : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt hh)
  have hn' : Gamma (z + h) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using add_pos hz hh')
  dsimp only [Function.comp_apply, Pi.div_apply, Pi.mul_apply, smul_eq_mul]
  rw [betaIntegral_eq_Gamma_mul_div _ _ hz hh']
  field_simp

private theorem digamma_eq {z : ℂ} (hz : 0 < z.re) :
    logDeriv Gamma (z / 2) - logDeriv Gamma 1 =
      2 * ∫ t : ℝ in Ioi 0, gammaNoise z t := by
  refine tendsto_nhds_unique ?_ (beta_tendsto_integral hz)
  refine ((gamma_sub_beta_tendsto (half_re_pos hz)).sub
    (gamma_sub_beta_tendsto (by simp))).congr' (Eventually.of_forall fun h => ?_)
  dsimp only
  ring

public theorem logDeriv_Gammaℝ {z : ℂ} (hz : 0 < z.re) :
    logDeriv Gammaℝ z = (logDeriv Gamma (z/2) - log Real.pi) / 2 := by
  have hd : HasDerivAt (fun w : ℂ => w / 2) (1/2) z := (hasDerivAt_id' z).div_const 2
  have hΓ := ((diff_gamma (half_re_pos hz)).hasDerivAt.comp z hd)
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hne : (Real.pi : ℂ) ^ (-z / 2) ≠ 0 := by
    rw [cpow_def_of_ne_zero hπ]; exact exp_ne_zero _
  have hp := ((hasDerivAt_id' z).neg.div_const 2).const_cpow (Or.inl hπ)
  have hΓne := Gamma_ne_zero_of_re_pos (half_re_pos hz)
  rw [logDeriv_apply, logDeriv_apply]
  unfold Gammaℝ
  rw [show deriv (fun w : ℂ => (Real.pi : ℂ) ^ (-w / 2) * Gamma (w / 2)) z = _
    from (hp.mul hΓ).deriv]
  dsimp only [Pi.neg_apply, Function.comp_apply]
  field_simp
  ring

/-- Integral formula for the logarithmic derivative multiplier in the right half-plane. -/
public theorem logDeriv_Gammaℝ_eq_integral {z : ℂ} (hz : 0 < z.re) :
    logDeriv Gammaℝ z = logDeriv Gammaℝ 2 + ∫ t : ℝ in Ioi 0, gammaNoise z t := by
  rw [logDeriv_Gammaℝ hz, logDeriv_Gammaℝ (by simp), div_self (by norm_num : (2 : ℂ) ≠ 0)]
  linear_combination (digamma_eq hz) / 2

/-! ## Weak Stirling estimates -/

public theorem norm_logDeriv_Gammaℝ_sub_log_le (a : ℝ) (ha : 0 < a) :
    ∃ C > (0 : ℝ), ∀ z : ℂ, a ≤ z.re → ‖2 * logDeriv Gammaℝ z - log z‖ ≤ C := by
  let δ := min a 2
  have hδ : 0 < δ := lt_min ha (by norm_num)
  refine ⟨‖2 * logDeriv Gammaℝ 2 - log 2‖ + 4 * (1 / δ), by positivity, ?_⟩
  intro z hz
  have hz' := ha.trans_le hz
  rw [logDeriv_Gammaℝ_eq_integral hz', mul_add,
    show ∀ x : ℂ, 2 * logDeriv Gammaℝ 2 + x - log z =
      2 * logDeriv Gammaℝ 2 - log 2 + (x - (log z - log 2)) by intro; ring]
  refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
  have hw : 0 < (2 : ℂ).re := by simp
  rw [← integral_fr hw hz', ← integral_const_mul,
    ← integral_sub ((integrableOn_gammaNoise hz').integrable.const_mul 2) (fr_int hw hz')]
  refine (norm_integral_le_of_norm_le
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0).integrable.const_mul 4)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ =>
      kernel_error (min_le_right ..) ((min_le_left ..).trans hz))).trans ?_
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hδ)]
  simp

private theorem log_shift {x y k : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≤ y + k * y) :
    Real.log x - Real.log y ≤ k := by
  rw [← Real.log_div hx.ne' hy.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hx hy)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hy]
  linarith

/-- Weak Stirling: uniform bounded error on a vertical strip. -/
public theorem norm_logDeriv_Gammaℝ_sub_le (a b : ℝ) (ha : 0 < a) :
    ∃ C > (0 : ℝ), ∀ z : ℂ, z.re ∈ Icc a b →
      ‖2 * logDeriv Gammaℝ z - Real.log (2 + |z.im|)‖ ≤ C := by
  obtain ⟨C, hC, H⟩ := norm_logDeriv_Gammaℝ_sub_log_le a ha
  refine ⟨C + (|b| + 2/a + Real.pi), by positivity, ?_⟩
  rintro z ⟨hz, hb⟩
  rw [← sub_add_sub_cancel (2 * logDeriv Gammaℝ z) (log z)]
  refine (norm_add_le ..).trans (add_le_add (H _ hz) ?_)
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [sub_re, ofReal_re, log_re, sub_im, ofReal_im, log_im, sub_zero]
  have hn : a ≤ ‖z‖ := hz.trans (re_le_norm _)
  have hn' := ha.trans_le hn
  refine add_le_add (abs_sub_le_iff.mpr ⟨log_shift hn' (by positivity) ?_,
    log_shift (by positivity) hn' ?_⟩) (abs_arg_le_pi _)
  · refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_pos (ha.trans_le hz)]
    have : |b| * 1 ≤ (|b| + 2/a) * (2 + |z.im|) := by
      gcongr
      · exact le_add_of_nonneg_right (by positivity)
      · linarith [abs_nonneg z.im]
    linarith [le_abs_self b]
  · have : 2 ≤ (|b| + 2/a) * ‖z‖ := by
      calc
        _ = (2/a) * a := (div_mul_cancel₀ _ ha.ne').symm
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (abs_nonneg _)
    linarith [abs_im_le_norm z]

private theorem noise_majorant (a b : ℝ) (ha : 0 < a) :
    ∃ C > (0 : ℝ), ∀ z : ℂ, a ≤ z.re → ∀ X : ℝ, 2 ≤ X → ‖z‖ ≤ X + b →
      ‖logDeriv Gammaℝ 2‖ + (∫ t : ℝ in Ioi 0, ‖gammaNoise z t‖) ≤ C * Real.log X := by
  let δ := min a 2
  have hδ : 0 < δ := lt_min ha (by norm_num)
  let A := ‖logDeriv Gammaℝ 2‖ + 4 * (1 / δ) + 3 * (|b| + 4 + |Real.log δ|)
  have hA : 0 ≤ A := by unfold A; positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨A / Real.log 2 + 3, by positivity, ?_⟩
  intro z hz X hX hn
  have hz' := ha.trans_le hz
  have hzδ : δ ≤ z.re := (min_le_left ..).trans hz
  have h2 : δ ≤ 2 := min_le_right ..
  have h := integral_mono_ae (integrableOn_gammaNoise hz').integrable.norm
    (((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0).integrable.const_mul 4).add
      (fr_int (by norm_num : 0 < (2 : ℂ).re) hz').norm)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ => kernel_le h2 hzδ)
  dsimp only [Pi.add_apply] at h
  rw [integral_add ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0).integrable.const_mul 4)
      (fr_int (by norm_num : 0 < (2 : ℂ).re) hz').norm,
    integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hδ),
    mul_zero, Real.exp_zero, neg_div_neg_eq] at h
  have hf := integral_norm_fr_le hδ (by simpa using h2 : δ ≤ (2 : ℂ).re) hzδ
    (show ‖z - 2‖ ≤ ‖z‖ + 2 by simpa using norm_sub_le z 2)
  have hx : Real.log (δ + (‖z‖ + 2)) - Real.log X ≤ |b| + 4 := by
    apply log_shift (by positivity) (by linarith)
    nlinarith [le_abs_self b, abs_nonneg b]
  calc
    _ ≤ A + 3 * Real.log X := by
      dsimp only [A]
      linarith [neg_le_abs (Real.log δ)]
    _ ≤ _ := by
      rw [add_mul]
      refine add_le_add ?_ le_rfl
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hX) hA

private theorem strip_majorant (a b : ℝ) (ha : 0 < a) :
    ∃ C > (0 : ℝ), ∀ z : ℂ, z.re ∈ Icc a b →
      ‖logDeriv Gammaℝ 2‖ + (∫ t : ℝ in Ioi 0, ‖gammaNoise z t‖) ≤
        C * Real.log (2 + |z.im|) := by
  obtain ⟨C, hC, H⟩ := noise_majorant a b ha
  refine ⟨C, hC, fun z hz => H z hz.1 _ (le_add_of_nonneg_right (abs_nonneg _)) ?_⟩
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [abs_of_pos (ha.trans_le hz.1)]
  linarith [hz.2]

private theorem logDeriv_le {z : ℂ} (hz : 0 < z.re) :
    ‖logDeriv Gammaℝ z‖ ≤ ‖logDeriv Gammaℝ 2‖ + (∫ t : ℝ in Ioi 0, ‖gammaNoise z t‖) := by
  rw [logDeriv_Gammaℝ_eq_integral hz]
  exact (norm_add_le ..).trans (add_le_add le_rfl (norm_integral_le_integral_norm _))

public theorem norm_logDeriv_Gammaℝ_le (a b : ℝ) (ha : 0 < a) :
    ∃ C > (0 : ℝ), ∀ z : ℂ, z.re ∈ Icc a b →
      ‖logDeriv Gammaℝ z‖ ≤ C * Real.log (2 + |z.im|) := by
  obtain ⟨C, hC, H⟩ := strip_majorant a b ha
  exact ⟨C, hC, fun z hz => (logDeriv_le (ha.trans_le hz.1)).trans (H z hz)⟩

public theorem norm_logDeriv_Gammaℝ_le_log_norm (a : ℝ) (ha : 0 < a) :
    ∃ C > (0 : ℝ), ∀ z : ℂ, a ≤ z.re →
      ‖logDeriv Gammaℝ z‖ ≤ C * Real.log (2 + ‖z‖) := by
  obtain ⟨C, hC, H⟩ := noise_majorant a 0 ha
  exact ⟨C, hC, fun z hz => (logDeriv_le (ha.trans_le hz)).trans
    (H z hz _ (le_add_of_nonneg_right (norm_nonneg _)) (by linarith))⟩

public theorem integral_norm_gammaNoise_le (a b : ℝ) (ha : 0 < a) :
    ∃ C > (0 : ℝ), ∀ z : ℂ, z.re ∈ Icc a b →
      (∫ t : ℝ in Ioi 0, ‖gammaNoise z t‖) ≤ C * Real.log (2 + |z.im|) := by
  obtain ⟨C, hC, H⟩ := strip_majorant a b ha
  exact ⟨C, hC, fun z hz => (le_add_of_nonneg_left (norm_nonneg _)).trans (H z hz)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
