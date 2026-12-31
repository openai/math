module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIKit

/-!
# Free dispersion identities

The flattened dispersion in ADS wave analysis. Explain its zero set
and the exact formula valid on the cone (and beyond).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false

public section

open RM

variable {s : Sense} {t h : ℝ}

theorem freeDisp_bound (hh : 0 ≤ h) :
    |freeDisp s t h - s.val * t| ≤ h := by
  simp only [freeDisp]
  generalize he : (if 0 < h then Real.smoothTransition (4 - |t| / h) else 0) = χ
  have small : |χ| ≤ 1 := by
    rw [← he]
    split
    · rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    · simp
  rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_mul, abs_of_nonneg hh]
  exact mul_le_of_le_one_left hh small

theorem abs_le_freeDisp (hh : 0 ≤ h) :
    |t| ≤ |freeDisp s t h| + h := by
  have g := abs_sub_abs_le_abs_sub (s.val * t) (freeDisp s t h)
  rw [abs_mul, Sense.abs_val, one_mul, abs_sub_comm] at g
  rw [add_comm]
  exact sub_le_iff_le_add.mp (g.trans (freeDisp_bound hh))

theorem freeDisp_eq (ht : |t| ≤ 3 * h) : freeDisp s t h = s.val * t - h := by
  simp only [freeDisp]
  rcases (show 0 ≤ h by linarith only [ht, abs_nonneg t]).eq_or_lt with he | hh
  · simp [← he]
  rw [ite_eq_left hh, Real.smoothTransition.one_of_one_le
    (by linarith only [(div_le_iff₀ hh).mpr ht]), one_mul]

theorem freeDisp_cone (hc : |s.val * t - h| ≤ 2 * h) :
    freeDisp s t h = s.val * t - h := by
  have hh : 0 ≤ h := by linarith only [(abs_nonneg _).trans hc]
  have g := abs_sub_abs_le_abs_sub (s.val * t) h
  rw [abs_mul, Sense.abs_val, one_mul, abs_of_nonneg hh] at g
  exact freeDisp_eq (by linarith only [g.trans hc])

theorem freeDisp_zero_iff (hh : 0 ≤ h) :
    freeDisp s t h = 0 ↔ s.val * t = h := by
  constructor <;> intro e
  · have ht : |t| ≤ h := by simpa [e] using abs_le_freeDisp (s := s) (t := t) hh
    exact sub_eq_zero.mp ((freeDisp_eq (by linarith only [ht, hh])).symm.trans e)
  · rw [freeDisp_cone, e, sub_self]
    rw [e, sub_self, abs_zero]
    exact mul_nonneg zero_le_two hh

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action
