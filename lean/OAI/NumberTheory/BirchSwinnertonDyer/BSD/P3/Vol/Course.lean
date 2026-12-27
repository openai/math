module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# A log-radius profile with decay to the right

For a scalar time amplitude of weight `-r * z.re`, this profile
is suitable when time `r` has a positive lower bound and a
polynomial upper bound. See `Course.le_of_time`.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Bound

namespace BSD.P3.Vol

noncomputable def Course (b : ℝ) (z : ℂ) : ℝ :=
  if 0 ≤ z.re then -b * z.re else ‖z‖ ^ 2

namespace Course

theorem right (b : ℝ) {z : ℂ} (h : 0 ≤ z.re) : Course b z = -b * z.re :=
  _root_.ite_eq_left h

theorem le_sq {b : ℝ} (hb : 0 ≤ b) (z : ℂ) : Course b z ≤ ‖z‖ ^ 2 := by
  unfold Course
  split
  · exact (mul_nonpos_of_nonpos_of_nonneg (by simpa) ‹_›).trans (sq_nonneg _)
  · exact le_rfl

theorem antitone {b c : ℝ} (h : b ≤ c) (z : ℂ) : Course c z ≤ Course b z := by
  unfold Course
  split
  · gcongr
  · exact le_rfl

theorem le_of_time {b r R : ℝ} (hb : b ≤ r) (hr : r ≤ R) (z : ℂ) :
    -r * z.re ≤ Course b z + R ^ 2 := by
  unfold Course
  split
  · exact (mul_le_mul_of_nonneg_right (neg_le_neg hb) ‹_›).trans
      (le_add_of_nonneg_right (sq_nonneg _))
  · next h =>
      refine (mul_le_mul_of_nonpos_right (neg_le_neg hr) (not_le.mp h).le).trans ?_
      have : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [← sq_abs]
        gcongr
        exact Complex.abs_re_le_norm z
      linarith [sq_nonneg (R+z.re), sq_nonneg z.re, sq_nonneg R]

end Course

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
