module
public import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

/-!
# Logarithmic derivative of real gamma
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped Classical
namespace OAI.NumberTheory.HeckeWeil.E1

open Complex
open scoped Real

section
variable {z : ℂ} (hz : 1 / 2 ≤ z.re)

/-- Majorant for series coefficients. -/
private def major (z : ℂ) (n : ℕ) := (1 + ‖z‖) / ((1 + n) * ‖z + n‖)

private lemma nz {v : ℂ} (h : 0 < v.re) (n : ℕ) : v + n ≠ 0 :=
  ne_zero_of_re_pos (by simpa using add_pos_of_pos_of_nonneg h (Nat.cast_nonneg n))

include hz

/-- Bound by a telescoping majorant built from `log (1 + A / x)`. -/
private lemma major_sum : Summable (major z) ∧
    (∑' n, major z n) ≤ 16 * Real.log (2 + ‖z‖) := by
  let A := 1 + ‖z‖
  have a : 0 < A := by unfold A; positivity
  let v (x : ℝ) := 16 * Real.log (1 + A / x)
  have dv (n : ℕ) : major z n ≤ v (1 + n) - v (1 + n + 1) := by
    let x : ℝ := 1 + n
    have hx : 0 < x := by unfold x; positivity
    change A / (x * ‖z + n‖) ≤ v x - v (x + 1)
    rw [show v x - v (x + 1) = 16 * Real.log ((1 + A / x) / (1 + A / (x + 1))) by
      rw [Real.log_div (by positivity) (by positivity), mul_sub]]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (Real.one_sub_inv_le_log_of_pos (by positivity)) (by norm_num))
    rw [show 1 - ((1 + A / x) / (1 + A / (x + 1)))⁻¹ = A / ((x + 1) * (x + A)) by field_simp; ring]
    have h := re_le_norm (z + n)
    simp only [add_re, natCast_re] at h
    have k := norm_sub_le (z + n) (n : ℂ)
    rw [add_sub_cancel_right, Complex.norm_natCast] at k
    have nz' : 0 < ‖z + n‖ := by linarith
    field_simp
    have b : x + A ≤ 8 * ‖z + n‖ := by unfold x A; linarith
    have c : x + 1 ≤ 2 * x := by unfold x; linarith
    nlinarith only [hx, nz', a, b, c]
  have bd (N : ℕ) : ∑ n ∈ Finset.range N, major z n ≤ 16 * Real.log (2 + ‖z‖) := by
    apply (Finset.sum_le_sum (fun n _ => dv n)).trans
    simp_rw [show ∀ n : ℕ, (1 : ℝ) + n + 1 = 1 + ↑(n + 1 : ℕ) by intros; push_cast; ring]
    rw [Finset.sum_range_sub' (fun n : ℕ => v (1 + n))]
    have t := Real.log_nonneg
      (show 1 ≤ 1 + A / (1 + N) by exact le_add_of_nonneg_right (by positivity))
    unfold v
    rw [Nat.cast_zero, add_zero, div_one, show 1 + A = 2 + ‖z‖ by unfold A; ring]
    linarith
  have s := summable_of_sum_range_le (by intro; unfold major; positivity) bd
  exact ⟨s, le_of_tendsto' s.hasSum.tendsto_sum_nat bd⟩

/-- Series expansion for a difference of digammas, by taking log derivative at
`x = 0` of `Γ(z) Γ(1) / (Γ(z - x) Γ(1 + x))`: in the Euler limit formula all
powers cancel, giving a product of quadratic factors. The majorant gives both
the locally uniform convergence for this manipulation and the final bound. -/
lemma digamma_series :
    HasSum (fun (n : ℕ) => (1 + (n : ℂ))⁻¹ - (z + n)⁻¹)
      (logDeriv Gamma z - logDeriv Gamma 1) ∧
    (∑' n : ℕ, ‖(1 + (n : ℂ))⁻¹ - (z + n)⁻¹‖) ≤ 16 * Real.log (2 + ‖z‖) := by
  have hp : 0 < z.re := by linarith
  have p := nz hp
  have q := nz (v := 1) (by simp)
  let a (n : ℕ) := (1 + (n : ℂ))⁻¹ - (z + n)⁻¹
  let b (n : ℕ) := ((1 + (n : ℂ)) * (z + n))⁻¹
  have eb (n : ℕ) : ‖b n‖ = ((1 + n) * ‖z + n‖)⁻¹ := by
    have : ‖1 + (n : ℂ)‖ = 1 + (n : ℝ) := by
      rw [← ofReal_one, ← ofReal_natCast, ← ofReal_add, norm_real,
        Real.norm_of_nonneg (by positivity)]
    unfold b; rw [norm_inv, norm_mul, this]
  have ba (n : ℕ) : ‖a n‖ ≤ major z n := by
    rw [show a n = (z - 1) * b n by unfold a b; field_simp [p, q]; ring,
      norm_mul, eb, major, div_eq_mul_inv]
    gcongr
    simpa [add_comm] using norm_sub_le z 1
  obtain ⟨sm, bm⟩ := major_sum hz
  have sa := sm.of_norm_bounded ba
  refine ⟨?_, (sa.norm.tsum_le_tsum ba sm).trans bm⟩
  -- Product of quadratic factors; control and take log derivative.
  let f (n : ℕ) (x : ℂ) := 1 + (x * a n - x ^ 2 * b n)
  let F (x : ℂ) := ∏' n, f n x
  have d0 : F 0 = 1 := by simp [F, f]
  have hm : MultipliableLocallyUniformlyOn f (Metric.ball 0 1) := by
    refine ((sa.norm.add sm).multipliableLocallyUniformlyOn_one_add Metric.isOpen_ball
      (Eventually.of_forall (fun n x hx => ?_)) (by intro; fun_prop))
    have h := mem_ball_zero_iff.mp hx
    apply (norm_sub_le ..).trans
    rw [norm_mul, norm_mul, norm_pow, eb, major, div_eq_mul_inv]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) h.le)
      (mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg x, norm_nonneg z]) (by positivity))
  have ld (n) : logDeriv (f n) 0 = a n := by
    simp [f, logDeriv_apply]
    simpa using! (((hasDerivAt_id' (0 : ℂ)).mul_const (a n)).sub
      ((hasDerivAt_pow 2 _).mul_const (b n))).deriv
  have LD : logDeriv F 0 = ∑' n, a n := by
    simpa only [ld] using logDeriv_tprod_eq_tsum Metric.isOpen_ball (Metric.mem_ball_self one_pos)
      (by intro; simp [f]) (by intro; unfold f; fun_prop) (by simp only [ld]; exact sa)
      hm (by change F 0 ≠ 0; simp [d0])
  -- Identify product using GammaSeq.
  have pf (n : ℕ) (x) : f n x =
      ((z - x + n) * (1 + x + n)) / ((z + n) * (1 + n)) := by
    unfold f a b
    field_simp [p, q]; ring
  have eq : F =ᶠ[𝓝 0] (fun x => (Gamma z * Gamma 1) / (Gamma (z - x) * Gamma (1 + x))) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show 0 < (1 : ℝ) / 2 by norm_num)] with x hx
    have nx := mem_ball_zero_iff.mp hx
    have u : 0 < (z - x).re := by simp; linarith [re_le_norm x]
    have v : 0 < (1 + x).re := by simp; linarith [(abs_le.mp (abs_re_le_norm x)).1]
    rw [eq_div_iff (mul_ne_zero (Gamma_ne_zero_of_re_pos u) (Gamma_ne_zero_of_re_pos v))]
    have hx' : x ∈ Metric.ball 0 1 := mem_ball_zero_iff.mpr (nx.trans (by norm_num))
    apply tendsto_nhds_unique
      (((hm.multipliable hx').hasProd.tendsto_prod_nat.comp
        (tendsto_add_atTop_nat 1)).mul ((GammaSeq_tendsto_Gamma _).mul (GammaSeq_tendsto_Gamma _)))
    apply ((GammaSeq_tendsto_Gamma z).mul (GammaSeq_tendsto_Gamma 1)).congr'
    filter_upwards [eventually_ne_atTop 0] with n hn
    simp_rw [Function.comp_apply, pf, Finset.prod_div_distrib, Finset.prod_mul_distrib, GammaSeq]
    have P (w : ℂ) (h : 0 < w.re) :
        ∏ k ∈ Finset.range (n + 1), (w + k) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun k _ => nz h k)
    have c : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    rw [cpow_add _ _ c, cpow_sub _ _ c]
    field_simp [show (n : ℂ) ^ x ≠ 0 by rw [cpow_def_of_ne_zero c]; simp,
      P _ u, P _ v, P _ hp, P 1 (by simp)]
  -- Now the log derivative also equals the difference of digammas.
  have d (w : ℂ) (h : 0 < w.re) := (differentiableAt_Gamma w
    (fun n => sub_ne_zero.mp (by simpa using nz h n))).hasDerivAt
  have gz := Gamma_ne_zero_of_re_pos hp
  have r := (hasDerivAt_const _ (Gamma z * Gamma 1)).div
    (((d (z - 0) (by simpa)).comp 0 ((hasDerivAt_id' _).const_sub z)).mul
      ((d (1 + 0) (by simp)).comp _ ((hasDerivAt_id' _).const_add 1))) (by simp [gz])
  have df := (r.congr_of_eventuallyEq eq).deriv
  convert! sa.hasSum using 1
  rw [← LD, logDeriv_apply F, df, d0]
  simp [logDeriv_apply]
  field_simp
  ring

end

/-- Series coefficients after change of normalization. -/
def gammaCoeff (s : ℂ) (n : ℕ) := (2 + 2 * (n : ℂ))⁻¹ - (s + 2 * n)⁻¹

/-- Constant in the expansion. -/
def gammaBase : ℂ := (logDeriv Gamma 1 - log π) / 2

/-- Digamma formula in `Gammaℝ` normalization. -/
lemma gammaSeries {s : ℂ} (hs : 1 ≤ s.re) :
    HasSum (gammaCoeff s) (logDeriv Gammaℝ s - gammaBase) ∧
    ∑' n, ‖gammaCoeff s n‖ ≤ 8 * Real.log (2 + ‖s‖) := by
  have hp : 1 / 2 ≤ (s / 2).re := by
    simpa using div_le_div_of_nonneg_right hs (show 0 ≤ (2 : ℝ) by simp)
  have p : 0 < (s / 2).re := by linarith
  obtain ⟨h, k⟩ := digamma_series hp
  have e (n) : gammaCoeff s n = ((1 + (n : ℂ))⁻¹ - (s / 2 + n)⁻¹) / 2 := by
    rw [gammaCoeff, show 2 + 2 * (n : ℂ) = (1 + n) * 2 by ring,
      show s + 2 * n = (s / 2 + n) * 2 by ring, mul_inv, mul_inv]; ring
  constructor
  · rw [funext e]
    convert! h.div_const 2 using 1
    have dg :=
      (differentiableAt_Gamma _ (fun n => sub_ne_zero.mp (by simpa using nz p n))).hasDerivAt
    have ng := Gamma_ne_zero_of_re_pos p
    simp only [logDeriv_apply, Gammaℝ,
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero), gammaBase]
    rw [show Gammaℝ = (fun x => exp (log π * (-x / 2))) * (Gamma ∘ (fun x => x / 2)) from
      funext fun x => by rw [Gammaℝ, cpow_def_of_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)]; rfl]
    erw [((((hasDerivAt_id' s).neg.div_const 2).const_mul (log π)).cexp.mul
      (dg.comp s ((hasDerivAt_id' s).div_const 2))).deriv]
    simp
    field_simp; ring
  · simp_rw [e, norm_div, norm_ofNat, tsum_div_const]
    rw [norm_div, norm_ofNat] at k
    linarith [Real.log_le_log (show 0 < 2 + ‖s‖ / 2 by positivity)
      (show 2 + ‖s‖ / 2 ≤ 2 + ‖s‖ by linarith [norm_nonneg s])]

lemma digamma_le {s : ℂ} (h : 1 ≤ s.re) :
    ‖logDeriv Gammaℝ s‖ ≤ ‖gammaBase‖ + 8 * Real.log (2 + ‖s‖) := by
  rw [← sub_add_cancel (logDeriv Gammaℝ s) gammaBase, add_comm]
  apply (norm_add_le ..).trans
  obtain ⟨a, b⟩ := gammaSeries h
  rw [← a.tsum_eq]
  gcongr
  exact (norm_tsum_le_tsum_norm a.summable.norm).trans b

end OAI.NumberTheory.HeckeWeil.E1
