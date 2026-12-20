module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-!
# The d log(e w/d) cost scale
-/

@[expose] public section
noncomputable section
open Real

namespace OAI.NumberTheory.BSD

/-- Logarithmic cost factor in jet estimates, typically for `0 ≤ d ≤ w`. -/
def logBall (w d : ℝ) : ℝ := d * Real.log (Real.exp 1 * w / d)

variable {w w' d d' : ℝ}

@[simp] theorem logBall_zero (w : ℝ) : logBall w 0 = 0 := by simp [logBall]

@[simp] theorem logBall_self (w : ℝ) : logBall w w = w := by
  by_cases h : w = 0
  · simp [h]
  simp [logBall, h]

theorem logBall_scale (k w d : ℝ) : logBall (k * w) (k * d) = k * logBall w d := by
  by_cases h : k = 0
  · simp [h]
  rw [logBall, mul_left_comm (exp 1) k w, mul_div_mul_left _ _ h, mul_assoc]
  rfl

theorem logBall_mono_left (hd : 0 ≤ d) (hw : 0 < w) (h : w ≤ w') :
    logBall w d ≤ logBall w' d := by
  rcases eq_or_lt_of_le hd with rfl | hd
  · simp
  unfold logBall
  gcongr

private lemma logBall_ratio (hw : w ≠ 0) :
    logBall w d = -(exp 1 * w) * (d / (exp 1 * w) * log (d / (exp 1 * w))) := by
  rw [logBall, ← inv_div d, log_inv]
  field_simp

theorem logBall_mono (h₀ : 0 ≤ d) (h : d ≤ d') (hw : d' ≤ w) :
    logBall w d ≤ logBall w d' := by
  rcases eq_or_lt_of_le (h₀.trans (h.trans hw)) with hw0 | hw0
  · have : d = d' := le_antisymm h (hw.trans (hw0.ge.trans h₀))
    rw [this]
  have hw1 : 0 < exp 1 * w := mul_pos (exp_pos _) hw0
  have H (x : ℝ) (h₁ : 0 ≤ x) (h₂ : x ≤ w) : x / (exp 1 * w) ∈ Set.Icc 0 (exp (-1)) := by
    refine ⟨div_nonneg h₁ hw1.le, ?_⟩
    rw [div_le_iff₀ hw1, exp_neg, inv_mul_cancel_left₀ (exp_pos _).ne']
    exact h₂
  rw [logBall_ratio hw0.ne', logBall_ratio hw0.ne']
  refine mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr hw1.le)
  exact mul_log_strictAntiOn.antitoneOn
    (H _ h₀ (h.trans hw)) (H _ (h₀.trans h) hw)
    (div_le_div_of_nonneg_right h hw1.le)

theorem le_logBall (h₀ : 0 ≤ d) (h : d ≤ w) : d ≤ logBall w d := by
  rcases eq_or_lt_of_le h₀ with rfl | h₀
  · simp
  exact (logBall_self d).ge.trans (logBall_mono_left h₀.le h₀ h)

theorem logBall_nonneg (h₀ : 0 ≤ d) (h : d ≤ w) : 0 ≤ logBall w d :=
  h₀.trans (le_logBall h₀ h)

theorem logBall_le (h₀ : 0 ≤ d) (h : d ≤ w) : logBall w d ≤ w :=
  (logBall_mono h₀ h le_rfl).trans_eq (logBall_self w)

theorem continuous_logBall (w : ℝ) : Continuous (logBall w) := by
  by_cases hw : w = 0
  · have : logBall w = fun _ => 0 := by funext; simp [logBall, hw]
    rw [this]; exact continuous_const
  convert
    (continuous_mul_log.comp (continuous_id.div_const (exp 1 * w))).const_mul (-(exp 1 * w))
    using 1
  funext d
  exact logBall_ratio hw

end OAI.NumberTheory.BSD
