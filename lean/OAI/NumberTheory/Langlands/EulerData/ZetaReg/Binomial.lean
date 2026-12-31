module

public import Mathlib.Analysis.Analytic.Binomial

/-!
# The binomial remainder for complex powers

A uniform estimate (`norm_rem`) on the remainder of expanding
`(x+a)^(-u)` through degree `k-1` in `a`, for large `x` in the closed
right half-plane.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData

open Set Filter Complex
open scoped Topology ComplexConjugate

namespace ZetaReg

/-- Remainder after the first k shifted powers. -/
def rem (k : ℕ) (x a u : ℂ) : ℂ :=
  (x+a) ^ (-u) - ∑ j ∈ Finset.range k,
    Ring.choose (-u) j * a ^ j * x ^ (-(u + j))

variable {x a u : ℂ}

lemma choose_succ (z : ℂ) (j : ℕ) :
    Ring.choose z (j+1) = Ring.choose z j * ((z-j)/(j+1)) := by
  rw [← mul_div_assoc, eq_div_iff (by exact_mod_cast Nat.succ_ne_zero j), mul_comm]
  simpa [nsmul_eq_mul] using Ring.choose_smul_choose z (Nat.le_succ j)

lemma diff_choose (j : ℕ) : Differentiable ℂ (fun z : ℂ ↦ Ring.choose z j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp_rw [choose_succ]
    exact ih.mul ((differentiable_id.sub_const _).div_const _)

variable {B : ℝ}

private lemma norm_choose (hB : 1 ≤ B) (hu : ‖u‖ ≤ B) (j : ℕ) :
    ‖Ring.choose (-u) j‖ ≤ B^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [choose_succ, norm_mul, pow_succ]
    refine mul_le_mul ih ?_ (norm_nonneg _) (by positivity)
    rw [norm_div, show ‖(j : ℂ) + 1‖ = j + (1 : ℝ) by exact_mod_cast norm_natCast (α := ℂ) (j+1),
      div_le_iff₀ (by positivity)]
    apply (norm_sub_le ..).trans
    rw [norm_neg, norm_natCast]
    nlinarith [(by positivity : (0 : ℝ) ≤ j)]

private lemma hasSum_binomial (u : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun j ↦ Ring.choose (-u) j * w^j) ((1+w)^(-u)) := by
  simpa only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul, zero_add] using
    (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := -u)).hasSum (y := w)
      (by rwa [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_one,
        ENNReal.ofReal_lt_ofReal_iff (by norm_num)])

private lemma norm_tail (hB : 1 ≤ B) (hu : ‖u‖ ≤ B) {w : ℂ}
    (hw : B * ‖w‖ ≤ 1/2) (k : ℕ) :
    ‖(1+w)^(-u) - ∑ j ∈ Finset.range k, Ring.choose (-u) j * w^j‖ ≤ (B * ‖w‖)^k * 2 := by
  have h := hasSum_binomial u (w := w) (by nlinarith [norm_nonneg w])
  refine (HasSum.norm_le_of_bounded
    ((hasSum_nat_add_iff (f := fun j ↦ Ring.choose (-u) j * w^j) k).mpr ?_)
    ((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right
      ((B * ‖w‖)^k)) ?_).trans (le_of_eq (by ring))
  · rw [sub_add_cancel]
    exact h
  · intro j
    rw [norm_mul, norm_pow]
    apply (mul_le_mul_of_nonneg_right (norm_choose hB hu _) (by positivity)).trans
    rw [← mul_pow, pow_add]
    gcongr

lemma log_mul (hx : x ≠ 0) (hxr : 0 ≤ x.re) {y : ℂ} (hy : 0 < y.re) :
    log (x*y) = log x + log y := by
  rw [log_mul_eq_add_log_iff hx (by intro e; simp [e] at hy)]
  have hx₁ := abs_le.mp (abs_arg_le_pi_div_two_iff.mpr hxr)
  have hy₁ := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (.inl hy))
  exact ⟨by linarith, by linarith⟩

lemma mul_cpow (hx : x ≠ 0) (hxr : 0 ≤ x.re) {y : ℂ} (hy : 0 < y.re) (u : ℂ) :
    (x*y)^u = x^u * y^u := by
  have hy' : y ≠ 0 := by intro e; simp [e] at hy
  rw [cpow_def_of_ne_zero (mul_ne_zero hx hy'), cpow_def_of_ne_zero hx,
    cpow_def_of_ne_zero hy', log_mul hx hxr hy, add_mul, exp_add]

private lemma rem_eq (hx : x ≠ 0) (hxr : 0 ≤ x.re) (ha : ‖a/x‖ < 1) (k : ℕ) (u : ℂ) :
    rem k x a u =
      x^(-u) * ((1+a/x)^(-u) - ∑ j ∈ Finset.range k, Ring.choose (-u) j * (a/x)^j) := by
  have hy : 0 < (1+a/x).re := by rw [add_re, one_re]; linarith [abs_le.mp (abs_re_le_norm (a/x))]
  rw [rem, show x+a = x*(1+a/x) by field_simp, mul_cpow hx hxr hy, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  rw [neg_add, cpow_add _ _ hx, cpow_neg _ (j : ℂ), cpow_natCast, div_pow]
  ring

lemma norm_cpow (x : ℂ) (hu : ‖u‖ ≤ B) :
    ‖x ^ (-u)‖ ≤ ‖x‖ ^ (-u.re) * Real.exp (Real.pi * B) := by
  apply (norm_cpow_le x _).trans
  rw [neg_re, neg_im, mul_neg, Real.exp_neg, div_inv_eq_mul]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul (abs_arg_le_pi x) ((abs_im_le_norm u).trans hu)
    (abs_nonneg _) Real.pi_pos.le

/-- Binomial remainder bound, uniform on bounded sets of powers and shifts. -/
lemma norm_rem (hB : 1 ≤ B) (hu : ‖u‖ ≤ B) (hxr : 0 ≤ x.re)
    {A : ℝ} (ha : ‖a‖ ≤ A) (hx : 2 * B * A < ‖x‖) (k : ℕ) :
    ‖rem k x a u‖ ≤ Real.exp (Real.pi * B) * 2 * (B*A)^k * ‖x‖ ^ (-(u.re + k)) := by
  have hA : 0 ≤ A := (norm_nonneg _).trans ha
  have hx' : 0 < ‖x‖ := lt_of_le_of_lt (by positivity) hx
  have hw : B * ‖a/x‖ ≤ 1/2 := by
    rw [norm_div, ← mul_div_assoc, div_le_iff₀ hx']
    nlinarith
  rw [rem_eq (norm_pos_iff.mp hx') hxr (by nlinarith [norm_nonneg (a/x)]), norm_mul]
  apply (mul_le_mul (norm_cpow x hu) (norm_tail hB hu hw k) (norm_nonneg _) (by positivity)).trans
  rw [norm_div, neg_add, Real.rpow_add hx', Real.rpow_neg hx'.le k, Real.rpow_natCast]
  apply le_trans (b := _ * ((B * (A / ‖x‖))^k * 2))
  · exact mul_le_mul_of_nonneg_left (by gcongr) (by positivity)
  · rw [← mul_div_assoc, div_pow]
    exact le_of_eq (by ring)

lemma rem_two (x a u : ℂ) :
    rem 2 x a u = (x+a) ^ (-u) - x ^ (-u) + u * (a * x ^ (-(u+1))) := by
  simp [rem, Finset.sum_range_succ]
  ring

lemma rem_two_zero (x a : ℂ) : rem 2 x a 0 = 0 := by simp [rem_two]

lemma deriv_rem_two (hx : x ≠ 0) (ha : x+a ≠ 0) :
    deriv (rem 2 x a) 0 = -log (x+a) + log x + a/x := by
  have h (z : ℂ) (hz : z ≠ 0) : HasDerivAt (fun u : ℂ ↦ z ^ (-u)) (-log z) 0 := by
    simp_rw [cpow_def_of_ne_zero hz]
    simpa using (((hasDerivAt_id' (0 : ℂ)).neg).const_mul (log z)).cexp
  have hd : DifferentiableAt ℂ (fun u : ℂ ↦ a * x ^ (-(u+1))) 0 := by
    simp_rw [cpow_def_of_ne_zero hx]
    fun_prop
  rw [show rem 2 x a = _ from funext (rem_two x a)]
  refine (((h _ ha).sub (h _ hx)).add ((hasDerivAt_id' _).mul hd.hasDerivAt)).deriv.trans ?_
  simp [cpow_neg, div_eq_mul_inv]

end ZetaReg
end OAI.NumberTheory.Langlands.EulerData
