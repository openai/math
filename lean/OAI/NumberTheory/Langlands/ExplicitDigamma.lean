module

public import OAI.NumberTheory.Langlands.ArchBounds

/-!
# Digamma difference and series via the beta integral
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Complex Filter Set MeasureTheory
open scoped Topology ComplexConjugate

set_option autoImplicit false


variable {a b : ℂ}

lemma diffGamma (ha : Gamma a ≠ 0) : DifferentiableAt ℂ Gamma a :=
  differentiableAt_Gamma a (fun m e ↦ ha ((Gamma_eq_zero_iff _).2 ⟨m, e⟩))

private lemma re_half_pos (ha : 0 < a.re) : 0 < (a/2).re := by
  simpa using (half_pos ha)

lemma digammaℝ_eq_of_ne_zero (ha : Gamma (a/2) ≠ 0) :
    digammaℝ a = (logDeriv Gamma (a/2) - Real.log Real.pi)/2 := by
  let c : ℂ := Real.log Real.pi
  let f (z : ℂ) := -(c/2)*z
  let g (z : ℂ) := z/2
  have e : Gammaℝ = fun z ↦ (exp ∘ f) z * (Gamma ∘ g) z := by
    ext1 z
    rw [Gammaℝ_def, cpow_def_of_ne_zero (by exact_mod_cast Real.pi_pos.ne'),
      ← ofReal_log Real.pi_pos.le]
    congr 2
    dsimp [f, c]
    ring
  have hf : HasDerivAt f (-(c/2)) a := by simpa only [mul_one] using (hasDerivAt_id' a).const_mul (-(c/2))
  have hg : HasDerivAt g (1/2) a := (hasDerivAt_id' a).div_const _
  rw [digammaℝ, e, logDeriv_fun_mul a (by exact exp_ne_zero _) ha
    (differentiableAt_exp.comp a hf.differentiableAt)
    ((diffGamma ha).comp a hg.differentiableAt),
    logDeriv_comp differentiableAt_exp hf.differentiableAt,
    logDeriv_comp (g := g) (x := a) (diffGamma ha) hg.differentiableAt,
    Complex.logDeriv_exp, Pi.one_apply, hf.deriv, hg.deriv]
  unfold g c
  ring

lemma digammaℝ_eq (ha : 0 < a.re) :
    digammaℝ a = (logDeriv Gamma (a/2) - Real.log Real.pi)/2 :=
  digammaℝ_eq_of_ne_zero (Gamma_ne_zero_of_re_pos (re_half_pos ha))

/-- Isolate the logarithmic derivative by the beta quotient, near the pole in
the second variable. -/
lemma tendsto_Gamma_sub_betaIntegral (ha : 0 < a.re) :
    Tendsto (fun t : ℝ ↦ Gamma t - betaIntegral a t) (𝓝[>] 0) (𝓝 (logDeriv Gamma a)) := by
  have h0 : Tendsto ofReal (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have h : Tendsto ofReal (𝓝[>] 0) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨h0, by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simpa using ht.ne'⟩
  have hga := Gamma_ne_zero_of_re_pos ha
  have hlim := ((diffGamma hga).hasDerivAt.tendsto_slope_zero.mul
    tendsto_self_mul_Gamma_nhds_zero).comp h
  rw [mul_one] at hlim
  have ha' : Tendsto (fun t : ℝ ↦ a+(t : ℂ)) (𝓝[>] 0) (𝓝 a) := by simpa using h0.const_add a
  refine (hlim.div ((diffGamma hga).continuousAt.tendsto.comp ha') hga).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  dsimp
  rw [betaIntegral_eq_Gamma_mul_div _ _ ha (by simpa)]
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have : Gamma (a+t) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using add_pos ha ht)
  field_simp

private lemma beta_step (a t : ℂ) {x : ℝ} (hx : 0 < x) :
    let y := Real.exp (-2*x)
    |-2*y| • ((y : ℂ) ^ (a/2-1) * (1-(y:ℂ)) ^ (t-1)) =
      2 * (archKernel a x * (1-(y:ℂ)) ^ t) := by
  intro y
  have hy : 0 < y := Real.exp_pos _
  have hy' : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have h : 1 - (y : ℂ) ≠ 0 := by exact_mod_cast (show 1-y ≠ 0 from (archDen_pos hx).ne')
  have he : exp (-2*x) = (y : ℂ) := by simp [y]
  have ha : (y : ℂ) ^ (a/2) = exp (-a*x) := by
    rw [cpow_def_of_ne_zero hy', ← ofReal_log hy.le]
    congr 1
    simp [y]
    ring
  rw [abs_of_neg (by linarith), real_smul, cpow_sub _ _ hy', cpow_sub _ _ h, cpow_one,
    cpow_one, ha, archKernel, he]
  push_cast
  field_simp

private lemma beta_change (ha : 0 < a.re) (hb : 0 < b.re) {t : ℂ} (ht : 0 < t.re) :
    (betaIntegral (a/2) t - betaIntegral (b/2) t) / 2 =
      ∫ x in Ioi (0 : ℝ), (archKernel a x - archKernel b x) * ↑(1 - Real.exp (-2*x)) ^ t := by
  let f (x : ℝ) := Real.exp (-2*x)
  have hf : f '' Ioi 0 = Ioo 0 1 := by
    ext y
    constructor
    · rintro ⟨x, (hx : 0 < x), rfl⟩
      exact ⟨Real.exp_pos _, sub_pos.mp (archDen_pos hx)⟩
    · rintro ⟨hy, hy'⟩
      refine ⟨Real.log y / -2, div_pos_of_neg_of_neg (Real.log_neg hy hy') (by norm_num), ?_⟩
      unfold f
      rw [mul_div_cancel₀ _ (by norm_num : (-2:ℝ) ≠ 0), Real.exp_log hy]
  have hi : StrictAnti f := fun _ _ h ↦ Real.exp_lt_exp.mpr (by linarith)
  have hd (x) (_ : x ∈ Ioi (0 : ℝ)) : HasDerivWithinAt f (-2 * f x) (Ioi 0) x := by
    rw [mul_comm]
    simpa only [mul_one] using
      ((hasDerivAt_id' x).const_mul (-2)).exp.hasDerivWithinAt (s := Ioi 0)
  rw [div_eq_iff (by norm_num : (2:ℂ) ≠ 0), betaIntegral, betaIntegral,
    ← intervalIntegral.integral_sub (betaIntegral_convergent (re_half_pos ha) ht)
      (betaIntegral_convergent (re_half_pos hb) ht),
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← hf,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi.injective.injOn,
    ← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only [f]
  rw [smul_sub, beta_step a t hx, beta_step b t hx, ofReal_sub, ofReal_one]
  ring

lemma digammaℝ_sub_eq_integral_archKernel (ha : 0 < a.re) (hb : 0 < b.re) :
    digammaℝ a - digammaℝ b =
      ∫ x in Ioi (0 : ℝ), archKernel b x - archKernel a x := by
  let f (t : ℝ) (x : ℝ) := (archKernel b x - archKernel a x) *
    (↑(1 - Real.exp (-2*x)) : ℂ) ^ (t : ℂ)
  have h : Tendsto (fun t ↦ ∫ x in Ioi 0, f t x) (𝓝[>] 0) (𝓝 (digammaℝ a - digammaℝ b)) := by
    rw [digammaℝ_eq ha, digammaℝ_eq hb, ← sub_div, sub_sub_sub_cancel_right]
    refine (((tendsto_Gamma_sub_betaIntegral (re_half_pos ha)).sub
      (tendsto_Gamma_sub_betaIntegral (re_half_pos hb))).div_const 2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [sub_sub_sub_cancel_left, beta_change hb ha (by simpa)]
  apply tendsto_nhds_unique h
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    (integrable_archKernel_sub hb ha).integrable.norm ?_
  · exact Eventually.of_forall fun t ↦ by
      apply Measurable.aestronglyMeasurable
      unfold f
      fun_prop
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    unfold f
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (archDen_pos hx), ofReal_re]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one (archDen_pos hx).le
      (sub_le_self _ (Real.exp_pos _).le) ht.le)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hpos := archDen_pos hx
    have hne := ofReal_ne_zero.mpr hpos.ne'
    unfold f
    simp_rw [cpow_def_of_ne_zero hne]
    have H : Tendsto ofReal (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have H' := (H.const_mul (log (↑(1 - Real.exp (-2*x))))).cexp
    rw [mul_zero, Complex.exp_zero] at H'
    simpa only [mul_one] using H'.const_mul (archKernel b x - archKernel a x)

lemma digammaℝ_sub_eq_integral (ha : 0 < a.re) (hb : 0 < b.re) :
    digammaℝ a - digammaℝ b =
      ∫ x in Ioi (0 : ℝ), (exp (-b*x) - exp (-a*x)) / (1 - exp (-2*x)) := by
  simpa only [archKernel, sub_div] using digammaℝ_sub_eq_integral_archKernel ha hb

/-- Digamma series obtained by expanding the geometric denominator. -/
lemma hasSum_digammaℝ_sub (ha : 0 < a.re) (hb : 0 < b.re) :
    HasSum (fun n : ℕ ↦ (b+2*n)⁻¹ - (a+2*n)⁻¹) (digammaℝ a - digammaℝ b) := by
  let f (n : ℕ) (x : ℝ) := exp (-(b+2*n)*x) - exp (-(a+2*n)*x)
  have h {z : ℂ} (hz : 0 < z.re) (n : ℕ) : (-(z+2*n)).re < 0 := by
    simp; exact (neg_nonpos.mpr (by positivity)).trans_lt hz
  have hf (n) : IntegrableOn (f n) (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi (h hb n) 0).integrable.sub
      (integrableOn_exp_mul_complex_Ioi (h ha n) 0).integrable
  have he (n) : (b+2*(n:ℕ))⁻¹ - (a+2*n)⁻¹ = ∫ x in Ioi 0, f n x := by
    unfold f
    rw [integral_sub (integrableOn_exp_mul_complex_Ioi (h hb n) 0)
      (integrableOn_exp_mul_complex_Ioi (h ha n) 0),
      integral_exp_mul_complex_Ioi (h hb n), integral_exp_mul_complex_Ioi (h ha n)]
    simp only [ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div]
  have hg (n) (x) : f n x = (exp (-b*x)-exp (-a*x)) * exp (-2*x)^n := by
    rw [sub_mul, ← exp_nat_mul, ← exp_add, ← exp_add]
    unfold f
    ring_nf
  have hn (x : ℝ) : ‖exp (-2*x)‖ = Real.exp (-2*x) := by simp [norm_exp]
  rw [digammaℝ_sub_eq_integral_archKernel ha hb]
  change Tendsto (fun s : Finset ℕ ↦ ∑ n ∈ s, _) atTop _
  simp_rw [he, ← integral_finsetSum _ (fun i _ ↦ (hf i).integrable)]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    (integrable_archKernel_sub hb ha).integrable.norm ?_
  · exact Eventually.of_forall fun s ↦ by unfold f; fun_prop
  · refine Eventually.of_forall fun s ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [archKernel, archKernel, ← sub_div, norm_div, norm_archDen hx, div_eq_mul_inv]
    apply (norm_sum_le ..).trans
    simp_rw [hg, norm_mul, norm_pow, hn, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hs := hasSum_geometric_of_lt_one (Real.exp_pos _).le (sub_pos.mp (archDen_pos hx))
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum _ fun _ _ ↦ by positivity
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [archKernel, archKernel, ← sub_div, div_eq_mul_inv]
    simp_rw [hg]
    have hh : ‖exp (-2*x)‖ < 1 := by rw [hn]; exact sub_pos.mp (archDen_pos hx)
    exact (hasSum_geometric_of_norm_lt_one hh).mul_left (exp (-b*x)-exp (-a*x))

end OAI.NumberTheory.Langlands
