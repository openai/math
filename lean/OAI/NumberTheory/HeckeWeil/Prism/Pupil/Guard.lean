module
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Hyperbolic estimates

A derivative comparison proves both the sharp star majorant and the
full-vs-capped density inequalities (including fourth-order cancellation).
-/

@[expose] public section
noncomputable section

open Set Filter Topology Real
namespace OAI.NumberTheory.HeckeWeil.Prism.Pupil

variable {x : ℝ}

/-- Hyperbolic sinc. -/
def gain (x : ℝ) : ℝ := dslope sinh 0 x

@[simp] theorem gain_zero : gain 0 = 1 := by simp [gain]

theorem gain_ne (hx : x ≠ 0) : gain x = sinh x / x := by
  simp [gain, dslope_of_ne _ hx, slope_def_field]

@[simp] theorem gain_neg (x : ℝ) : gain (-x) = gain x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [gain_ne (neg_ne_zero.mpr hx), gain_ne hx, sinh_neg, neg_div_neg_eq]

theorem gain_pos (x : ℝ) : 0 < gain x := by
  wlog hx : 0 ≤ x generalizing x
  · rw [← gain_neg]
    exact this _ (by linarith)
  obtain rfl | h := hx.eq_or_lt
  · simp
  rw [gain_ne h.ne']
  exact div_pos (sinh_pos_iff.mpr h) h

@[fun_prop]
theorem continuous_gain : Continuous gain := by
  exact continuousOn_univ.mp ((continuousOn_dslope univ_mem).mpr
    ⟨continuous_sinh.continuousOn, (hasDerivAt_sinh _).differentiableAt⟩)

/-- Factor in radial density. -/
def guard (x : ℝ) : ℝ := cosh x / gain x ^ 3

theorem guard_ne (hx : x ≠ 0) : guard x = x ^ 3 * cosh x / sinh x ^ 3 := by
  rw [guard, gain_ne hx, div_pow, div_div_eq_mul_div]
  ring

@[simp] theorem guard_zero : guard 0 = 1 := by simp [guard]

@[simp] theorem guard_neg (x : ℝ) : guard (-x) = guard x := by simp [guard]

@[simp] theorem guard_abs (x : ℝ) : guard |x| = guard x := by
  rcases abs_cases x with h | h <;> rw [h.1]
  simp

theorem guard_pos (x : ℝ) : 0 < guard x :=
  div_pos (cosh_pos _) (pow_pos (gain_pos _) _)

@[fun_prop]
theorem continuous_guard : Continuous guard :=
  continuous_cosh.div (continuous_gain.pow _) fun _ => pow_ne_zero _ (gain_pos _).ne'

theorem increasing {f f' : ℝ → ℝ}
    (hc : Continuous f) (d : ∀ x, 0 < x → HasDerivAt f (f' x) x) (h : ∀ x, 0 < x → 0 ≤ f' x) :
    MonotoneOn f (Ici 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) hc.continuousOn (f' := f')
  · rw [interior_Ici]
    exact fun x hx => (d x hx).hasDerivWithinAt
  · rwa [interior_Ici]

theorem tangent_lo (hx : 0 ≤ x) : 0 ≤ x * cosh x - sinh x := by
  have m := increasing (by fun_prop) (fun y _ =>
    (((hasDerivAt_id' y).mul (hasDerivAt_cosh y)).sub (hasDerivAt_sinh y))) (fun y hy => by
      linarith [mul_pos hy (sinh_pos_iff.mpr hy)])
  simpa using m (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx

theorem tangent_hi (hx : 0 ≤ x) : x * cosh x - sinh x ≤ x * sinh x ^ 2 := by
  have h : cosh x ≤ 1 + sinh x ^ 2 := by
    nlinarith [cosh_sq_sub_sinh_sq x, one_le_cosh x]
  linarith [mul_le_mul_of_nonneg_left h hx, self_le_sinh_iff.mpr hx]

/-- Numerator in derivative of guard. -/
def gap (x : ℝ) : ℝ := x * (3 + 2 * sinh x ^ 2) - 3 * cosh x * sinh x

@[fun_prop] theorem continuous_gap : Continuous gap := by unfold gap; fun_prop

theorem gap_d (x : ℝ) :
    HasDerivAt gap (4 * sinh x * (x * cosh x - sinh x)) x := by
  convert! ((hasDerivAt_id' x).mul
    ((((hasDerivAt_sinh x).fun_pow 2).const_mul 2).const_add 3)).sub
      (((hasDerivAt_cosh x).const_mul 3).mul (hasDerivAt_sinh x)) using 1
  dsimp
  linear_combination 3 * cosh_sq_sub_sinh_sq x

theorem gap_nonneg (hx : 0 ≤ x) : 0 ≤ gap x := by
  have m := increasing continuous_gap (fun y _ => gap_d y) (fun y hy =>
    mul_nonneg (mul_nonneg (by norm_num) (sinh_pos_iff.mpr hy).le) (tangent_lo hy.le))
  simpa [gap] using m (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx

theorem gap_hi (hx : 0 ≤ x) : gap x ≤ x * sinh x ^ 4 := by
  have m := increasing (by fun_prop) (fun y _ =>
    ((hasDerivAt_id' y).mul ((hasDerivAt_sinh y).fun_pow 4)).sub (gap_d y)) (fun y hy => by
      have hs := sinh_pos_iff.mpr hy
      dsimp
      linear_combination
        4 * sinh y * tangent_hi hy.le +
        4 * y * sinh y ^ 3 * one_le_cosh y + pow_nonneg hs.le 4)
  simpa [gap] using m (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx

theorem guard_d (hx : 0 < x) :
    HasDerivAt guard (-(x ^ 2 * gap x / sinh x ^ 4)) x := by
  refine HasDerivAt.congr_of_eventuallyEq ?_
    ((eventually_ne_nhds hx.ne').mono (fun _ h => guard_ne h))
  convert! (((hasDerivAt_id' x).fun_pow 3).mul (hasDerivAt_cosh x)).div
    ((hasDerivAt_sinh x).fun_pow 3) (by positivity) using 1
  dsimp [gap]
  field_simp
  linear_combination 3 * x * cosh_sq_sub_sinh_sq x

theorem guard_anti : AntitoneOn guard (Ici 0) := by
  have m := increasing (by fun_prop) (fun _ h => (guard_d h).neg) (fun x hx => by
    rw [neg_neg]
    have := gap_nonneg hx.le
    positivity)
  exact fun _ hu _ hv h => neg_le_neg_iff.mp (m hu hv h)

theorem guard_le (x : ℝ) : guard x ≤ 1 := by
  rw [← guard_abs, ← guard_zero]
  exact guard_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr (abs_nonneg _)) (abs_nonneg _)

theorem guard_lo (x : ℝ) : 1 - guard x ≤ x ^ 4 / 4 := by
  have m := increasing (by fun_prop) (fun y hy =>
    (guard_d hy).add (((hasDerivAt_id' y).fun_pow 4).div_const 4)) (fun y hy => by
      dsimp
      have hs := sinh_pos_iff.mpr hy
      field_simp
      linear_combination y ^ 2 * gap_hi hy.le)
  have h := m (mem_Ici.mpr le_rfl) (mem_Ici.mpr (abs_nonneg x)) (abs_nonneg x)
  simp [(show Even 4 from ⟨2, rfl⟩).pow_abs] at h
  linarith

theorem guard_tail {x : ℝ} (hx : 0 ≤ x) : x * guard x ≤ 8 := by
  rcases le_or_gt x 1 with h | h
  · linarith [mul_le_mul_of_nonneg_left (guard_le x) hx]
  have h0 : 0 < x := by linarith
  have s := self_le_sinh_iff.mpr hx
  have hs := sinh_pos_iff.mpr h0
  have s2 : x ^ 2 ≤ 2 * sinh x := by
    obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y := ⟨x / 2, by ring⟩
    have hy : 0 ≤ y := by linarith
    have t := self_le_sinh_iff.mpr hy
    rw [sinh_two_mul]
    nlinarith [sinh_lt_cosh y]
  have c : cosh x ≤ 2 * sinh x := by nlinarith [cosh_sq_sub_sinh_sq x]
  rw [guard_ne h0.ne']
  field_simp
  linear_combination mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) s2 2) c
    (cosh_pos x).le (sq_nonneg _)

end OAI.NumberTheory.HeckeWeil.Prism.Pupil
