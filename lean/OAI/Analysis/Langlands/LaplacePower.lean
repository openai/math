module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import OAI.Analysis.Langlands.LaplaceVerticalStrips

/-!
# Laplace transform of a power
-/

@[expose] public section

noncomputable section

namespace OAI.Analysis.Langlands

open Set Filter Complex MeasureTheory
open scoped Topology ContDiff ComplexConjugate

variable {s z : ℂ}

def gammaKernel (s z : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (s-1) * exp (-z*x)

lemma norm_gammaKernel {x : ℝ} (hx : 0 < x) :
    ‖gammaKernel s z x‖ = x ^ (s.re-1) * Real.exp (-z.re*x) := by
  simp [gammaKernel, norm_cpow_eq_rpow_re_of_pos hx, norm_exp]

lemma integrable_gammaKernel (hs : 0 < s.re) (hz : 0 < z.re) :
    IntegrableOn (gammaKernel s z) (Ioi 0) := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (s := s.re-1) (by linarith) zero_lt_one hz
  simp only [Real.rpow_one] at hi
  refine hi.integrable.mono' (by unfold gammaKernel; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact (norm_gammaKernel hx).le

lemma integral_gammaKernel (hs : 0 < s.re) (hz : 0 < z.re) :
    ∫ x in Ioi 0, gammaKernel s z x = z^(-s) * Gamma s := by
  let f := (Ioi (0 : ℝ)).indicator (fun x ↦ (x : ℂ) ^ (s-1))
  have e (w : ℂ) : (fun x : ℝ ↦ exp (w*x) • f x) =
      (Ioi 0).indicator (gammaKernel s (-w)) := by
    ext x : 1
    by_cases hx : x ∈ Ioi (0:ℝ)
    · simp [f, hx, gammaKernel, mul_comm]
    simp [f, hx]
  have hv (w : ℂ) : laplace f (-w) = ∫ x in Ioi 0, gammaKernel s w x := by
    rw [laplace_eq_integral, e, neg_neg, integral_indicator measurableSet_Ioi]
  rw [← hv]
  let U := {w : ℂ | 0 < w.re}
  have hf : AnalyticOnNhd ℂ (fun w ↦ laplace f (-w)) U := by
    intro w hw
    have h : ∀ᶠ u in 𝓝 (-w), LaplaceIntegrable f u := by
      filter_upwards [((isOpen_lt continuous_const (continuous_re.comp continuous_neg)).mem_nhds
        (by simpa [U] using hw : 0 < (- -w).re))] with u hu
      rw [LaplaceIntegrable, e, integrable_indicator_iff measurableSet_Ioi]
      exact integrable_gammaKernel hs hu
    exact (analyticAt_laplace h).comp analyticAt_id.neg
  have hg : AnalyticOnNhd ℂ (fun w ↦ w^(-s) * Gamma s) U :=
    ((show DifferentiableOn ℂ (fun w ↦ w^(-s) * Gamma s) U from
      fun w hw ↦ ((differentiableAt_id.cpow_const (.inl hw)).mul_const _).differentiableWithinAt)
      |>.analyticOnNhd (isOpen_lt continuous_const continuous_re))
  have hc : Convex ℝ U := convex_halfSpace_gt reLm.isLinear _
  refine hf.eqOn_of_preconnected_of_frequently_eq hg hc.isPreconnected
    (show (↑(1:ℝ) : ℂ) ∈ U by simp [U]) ?_ hz
  have ht : Tendsto ofReal (𝓝[≠] (1:ℝ)) (𝓝[≠] (↑(1:ℝ) : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_ofReal.continuousAt.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono (fun _ hx ↦ ofReal_injective.ne hx)⟩
  apply ht.frequently
  apply Eventually.frequently
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by norm_num : (0:ℝ)<1))]
    with x hx
  rw [hv]
  simp only [gammaKernel, neg_mul]
  rw [Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hx, one_div, inv_cpow, cpow_neg]
  rw [arg_ofReal_of_nonneg (le_of_lt hx)]
  exact Real.pi_pos.ne

lemma integral_norm_gammaKernel (hs : 0 < s.re) (hz : 0 < z.re) :
    ∫ x in Ioi 0, ‖gammaKernel s z x‖ = z.re^(-s.re) * Real.Gamma s.re := by
  rw [Real.rpow_neg hz.le, ← Real.inv_rpow hz.le, ← one_div,
      ← Real.integral_rpow_mul_exp_neg_mul_Ioi hs hz]
  exact setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ by simp [norm_gammaKernel hx])

lemma hasSum_gammaBose (hs : 1 < s.re) (hz : 0 < z.re) :
    HasSum (fun n : ℕ ↦ (z+2*n)^(-s) * Gamma s)
      (∫ x in Ioi 0, gammaKernel s z x / (1 - exp (-2*x))) := by
  have hs' : 0 < s.re := by linarith
  have hz' (n : ℕ) : 0 < (z+2*n).re := by simp; positivity
  have hn : Summable (fun n : ℕ ↦ (z+2*n).re ^ (-s.re)) := by
    have h : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-s.re)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    apply h.of_norm_bounded_eventually_nat
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hz' n).le _)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by simp; linarith) (by linarith)
  have hu := hasSum_integral_of_summable_integral_norm
    (fun n ↦ (integrable_gammaKernel hs' (hz' n)).integrable)
    ((hn.mul_right (Real.Gamma s.re)).congr (fun n ↦ (integral_norm_gammaKernel hs' (hz' n)).symm))
  simp_rw [fun n ↦ integral_gammaKernel hs' (hz' n)] at hu
  convert! hu using 1
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ ?_)
  have hx' : ‖exp (-2*x)‖ < 1 := by
    simp [norm_exp]
    linarith [show 0 < x from hx]
  rw [div_eq_mul_inv, ← tsum_geometric_of_norm_lt_one hx', ← tsum_mul_left]
  refine tsum_congr (fun n ↦ ?_)
  rw [gammaKernel, gammaKernel, mul_assoc, ← exp_nat_mul, ← exp_add]
  ring_nf

lemma decay_gammaKernel (hs : 1 ≤ s.re) {a : ℝ} (ha : a < z.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 0 < x → ‖gammaKernel s z x‖ ≤ C * Real.exp (-a*x) := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s.re-1) _ (sub_pos.mpr ha)).eventually
      (ge_mem_nhds zero_lt_one))
  let C := max 1 (R ^ (s.re-1))
  refine ⟨C, zero_le_one.trans (le_max_left ..), fun x hx ↦ ?_⟩
  rw [norm_gammaKernel hx, show -z.re * x = -(z.re-a)*x + -a*x by ring,
    Real.exp_add, ← mul_assoc]
  gcongr
  rcases le_total R x with h|h
  · exact (hR x h).trans (le_max_left ..)
  · apply le_trans _ (le_max_right ..)
    apply le_trans _ (Real.rpow_le_rpow hx.le h (by linarith))
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx.le))

private lemma bound_gammaKernel (hs : 1 ≤ s.re) (hz : 0 < z.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 0 < x → ‖gammaKernel s z x‖ ≤ C := by
  simpa using decay_gammaKernel hs hz

set_option backward.isDefEq.respectTransparency.types false in
lemma lipschitz_gammaKernel (hs : 2 ≤ s.re) (hz : 0 < z.re) :
    ∃ C, LipschitzWith C ((Ioi 0).indicator (gammaKernel s z)) := by
  have hs' : s - 1 ≠ 0 := by rw [sub_ne_zero]; rintro rfl; norm_num at hs
  obtain ⟨A,hA,h⟩ := bound_gammaKernel (s := s) (by linarith) hz
  obtain ⟨B,hB,g⟩ := bound_gammaKernel (s := s-1) (by simp; linarith) hz
  let C := max B (‖s-1‖ * B + ‖z‖*A)
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt (gammaKernel s z)
      ((s-1)*gammaKernel (s-1) z x - z * gammaKernel s z x) x := by
    have d : HasDerivAt (fun x : ℝ ↦ exp (-z*x)) (exp (-z*x)*(-z)) x := by
      simpa using ((hasDerivAt_id' x).ofReal_comp.const_mul (-z)).cexp
    convert! (hasDerivAt_ofReal_cpow_const hx.ne' hs').mul d using 1
    simp [gammaKernel]
    ring
  have hdd (x : ℝ) (hx : 0 < x) : ‖deriv (gammaKernel s z) x‖ ≤ C := by
    rw [(hd x hx).deriv]
    apply (norm_sub_le ..).trans
    rw [norm_mul, norm_mul]
    apply le_trans _ (le_max_right ..)
    exact add_le_add
      (mul_le_mul_of_nonneg_left (g x hx) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (h x hx) (norm_nonneg _))
  have h0 (x y : ℝ) (hx : x ∈ Ioi 0) (hy : y ∉ Ioi 0) :
      ‖gammaKernel s z x‖ ≤ C * ‖x-y‖ := by
    have hx' : 0 < x := hx
    have hy' : y ≤ 0 := le_of_not_gt hy
    rw [show gammaKernel s z x = gammaKernel (s-1) z x * x by
      simp only [gammaKernel]
      conv_lhs =>
        rw [← sub_add_cancel (s-1) 1, cpow_add _ _ (by exact_mod_cast hx'.ne'), cpow_one]
      ring]
    rw [norm_mul, norm_real, Real.norm_of_nonneg hx'.le, Real.norm_of_nonneg (by linarith)]
    exact mul_le_mul ((g x hx').trans (le_max_left ..)) (by linarith) hx'.le
      (hB.trans (le_max_left ..))
  refine ⟨⟨C,hB.trans (le_max_left ..)⟩, LipschitzWith.of_dist_le_mul (fun x y ↦ ?_)⟩
  rw [dist_eq_norm, dist_eq_norm]
  simp only [indicator]
  split_ifs with hx hy hy
  · exact (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun x hx ↦ (hd x hx).differentiableAt) hdd hy hx
  · rw [sub_zero]
    exact h0 x y hx hy
  · rw [norm_sub_rev, sub_zero, norm_sub_rev x]
    exact h0 y x hy hx
  · rw [sub_zero, norm_zero]
    positivity

end OAI.Analysis.Langlands
