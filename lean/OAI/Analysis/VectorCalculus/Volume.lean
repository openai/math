module

public import OAI.Analysis.VectorCalculus.Definition
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! ## Coarse integral estimate on a ball -/

namespace OAI.Analysis

public section
open _root_.MeasureTheory Metric

namespace VectorCalculus

theorem volume_closedBall_le_max (x : R3) (r : ℝ) :
    volume.real (closedBall x r) ≤ max 0 r ^ 3 * 6 := by
  rw [Measure.real, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal (by positivity),
    max_comm r]
  gcongr
  linarith only [Real.pi_le_four]

theorem volume_closedBall_le (x : R3) {r : ℝ} (h : 0 ≤ r) :
    volume.real (closedBall x r) ≤ r ^ 3 * 6 := by
  simpa only [max_eq_right h] using volume_closedBall_le_max x r

theorem norm_integral_closedBall_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : R3 → E} {x : R3} {r C : ℝ} (hr : 0 ≤ r)
    (h : ∀ y ∈ closedBall x r, ‖f y‖ ≤ C) :
    ‖∫ y in closedBall x r, f y‖ ≤ C * (r ^ 3 * 6) :=
  (norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top h).trans
    (mul_le_mul_of_nonneg_left (volume_closedBall_le x hr)
      ((norm_nonneg _).trans (h x (mem_closedBall_self hr))))

end VectorCalculus

end

end OAI.Analysis
