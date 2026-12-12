module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Logarithmic intervals

Small distances between logarithms control distances multiplicatively, and conversely.
Throughout, the scale variable is positive.
-/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation

open Real

variable {s t r z : ℝ}

/-- The closed interval centered on `exp z` in logarithmic coordinates. -/
lemma mem_log_Icc :
    s ∈ Set.Icc (exp (z - r)) (exp (z + r)) ↔ 0 < s ∧ |log s - z| ≤ r := by
  constructor
  · rintro ⟨hs₁, hs₂⟩
    have hs := (exp_pos _).trans_le hs₁
    rw [← le_log_iff_exp_le hs] at hs₁
    rw [← log_le_iff_le_exp hs] at hs₂
    exact ⟨hs, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · rw [abs_le]
    rintro ⟨hs, hs₁, hs₂⟩
    exact ⟨(le_log_iff_exp_le hs).mp (by linarith),
      (log_le_iff_le_exp hs).mp (by linarith)⟩

lemma abs_sub_le_of_log_close
    (hs : 0 < s) (ht : 0 < t) (hr : r ≤ 1) (h : |log s - log t| ≤ r) :
    |s - t| ≤ 2 * r * s := by
  rw [abs_sub_comm] at h ⊢
  rw [← div_le_iff₀ hs]
  convert (abs_exp_sub_one_le (h.trans hr)).trans
    (mul_le_mul_of_nonneg_left h (by norm_num)) using 1
  rw [exp_sub, exp_log ht, exp_log hs, div_sub_one hs.ne']
  rw [abs_div, abs_of_pos hs]

lemma le_abs_sub_of_log_far
    (hs : 0 < s) (ht : 0 < t) (hr : r ≤ 1) (h : r ≤ |log s - log t|) :
    r * s ≤ 2 * |s - t| := by
  rcases le_total r 0 with hr' | hr'
  · exact (mul_nonpos_of_nonpos_of_nonneg hr' hs.le).trans (by positivity)
  have hexp := add_one_le_exp r
  rcases le_abs.mp h with h | h
  · have h' := hexp.trans (exp_le_exp.mpr h)
    rw [exp_sub, exp_log hs, exp_log ht, le_div_iff₀ ht] at h'
    calc
      _ = r * (s - t) + r * t := by ring
      _ ≤ |s - t| + |s - t| := by
        refine add_le_add ?_ (le_trans ?_ (le_abs_self _))
        · exact (mul_le_mul_of_nonneg_left (le_abs_self _) hr').trans
            (mul_le_of_le_one_left (abs_nonneg _) hr)
        · linarith
      _ = _ := by ring
  · rw [neg_sub] at h
    have h' := hexp.trans (exp_le_exp.mpr h)
    rw [exp_sub, exp_log ht, exp_log hs, le_div_iff₀ hs] at h'
    linarith [neg_le_abs (s - t), abs_nonneg (s - t)]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation
