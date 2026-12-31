module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Complex absolute value exponents
-/

@[expose] public section

namespace OAI.Analysis.Langlands

noncomputable section

variable {K : Type*} [Field K] (q : ℝ) (ι : K →+* ℂ)

/-- Complex exponent `log_q |ι x|`. Use for `q > 1` and nonzero `x`. -/
def complexExp (x : K) : ℝ :=
  Real.log ‖ι x‖ / Real.log q

lemma complexExp_one : complexExp q ι 1 = 0 := by simp [complexExp]

lemma complexExp_mul {x y} (hx : x ≠ 0) (hy : y ≠ 0) :
    complexExp q ι (x * y) = complexExp q ι x + complexExp q ι y := by
  unfold complexExp
  rw [map_mul, norm_mul, Real.log_mul (by simp [hx]) (by simp [hy]), add_div]

lemma complexExp_inv (x) : complexExp q ι x⁻¹ = -complexExp q ι x := by
  simp [complexExp, neg_div]

lemma complexExp_pow (x) (n : ℕ) :
    complexExp q ι (x ^ n) = n * complexExp q ι x := by
  unfold complexExp
  rw [map_pow, norm_pow, Real.log_pow, mul_div_assoc]

lemma complexExp_zpow (x) (n : ℤ) :
    complexExp q ι (x ^ n) = n * complexExp q ι x := by
  unfold complexExp
  rw [map_zpow₀, norm_zpow, Real.log_zpow, mul_div_assoc]

lemma complexExp_base (n : ℕ) (hn : 1 < n) : complexExp n ι n = 1 := by
  have : 1 < (n : ℝ) := by exact_mod_cast hn
  simpa [complexExp] using div_self (Real.log_pos this).ne'

variable {q ι}

lemma complexExp_of_norm_eq (hq : 1 < q) {x r} (h : ‖ι x‖ = q ^ (r : ℝ)) :
    complexExp q ι x = r := by
  rw [complexExp, h, Real.log_rpow (by linarith),
    mul_div_cancel_right₀ _ (Real.log_pos hq).ne']

lemma rpow_complexExp (hq : 1 < q) {x : K} (hx : x ≠ 0) :
    q ^ complexExp q ι x = ‖ι x‖ := by
  rw [Real.rpow_def_of_pos (by linarith), complexExp,
    mul_div_cancel₀ _ (Real.log_pos hq).ne', Real.exp_log (by simp [hx])]

end

end OAI.Analysis.Langlands
