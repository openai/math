module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mix.SpSheet
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window

/-!
# Tangent estimates from sheets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mix

open scoped Ac

variable {R : Arith} {v : R.Place}

variable {s : Specialization v} [s.Good] [SlopeTensor R] [EvalRank]
variable (h : Sheets s) (e : v.Eval) (C : R.Bundle)
include h

theorem duration (a b) (Y Z) :
    e.gap (s.sp a b C Y) (s.sp a b C Z) = width a b * e.winGap s C (width a b) Y Z := by
  obtain ⟨p⟩ := h C (width a b)
  rw [p.formula e le_rfl]
  rcases le_or_gt (b - a) 0 with hn | hp
  · simp [width, max_eq_right hn, e.trace_of_nonpos _ hn]
  · have hw : width a b = b - a := max_eq_left hp.le
    have hpos : 0 < width a b := hw.symm ▸ hp
    rw [← hw, p.win e hpos le_rfl, mul_sub, mul_div_cancel₀ _ hpos.ne', mul_comm]

private theorem zero {d} (hd : d ≤ 0) (Y Z) : e.winGap s C d Y Z = 0 := by
  rw [Place.Eval.winGap, duration h]
  simp [width, max_eq_right hd]

theorem win_laws : WinGapLaws e s C where
  duration := duration h e C
  of_ge d Y Z hd hle := by
    obtain ⟨p⟩ := h C (d+1)
    have hw : width (-d) 0 = d := by simp [width, max_eq_left hd.le]
    have ht : width (-d) 0 < d + 1 := hw.trans_lt (lt_add_one d)
    rw [Place.Eval.winGap, ← p.rep ht.le, ← p.rep ht.le,
      p.of_ge e (v.killed_window ..) ht hle, e.len_window, hw, mul_div_cancel_right₀ _ hd.ne']
  bound d Y Z := by
    rcases le_or_gt d 0 with hd | hd
    · rw [zero h e C hd]
      exact gap_nonneg ..
    obtain ⟨p⟩ := h C (d+1)
    have hw : width (-d) 0 = d := by simp [width, max_eq_left hd.le]
    have ht : width (-d) 0 < d + 1 := hw.trans_lt (lt_add_one d)
    rw [Place.Eval.winGap, ← p.rep ht.le, ← p.rep ht.le, div_le_iff₀ hd]
    simpa only [e.len_window, hw] using p.upper e (v.killed_window ..) ht Y Z
  mono Y Z d D hle := by
    change e.winGap s C d Y Z ≤ e.winGap s C D Y Z
    rcases le_or_gt d 0 with hd | hd
    · rw [zero h e C hd]
      rcases le_total D 0 with hn | hp
      · exact (zero h e C hn ..).ge
      · exact div_nonneg (e.gap_nonneg (v.isLocal_reduce ..) ..) hp
    obtain ⟨p⟩ := h C D
    rw [p.win e hd hle, p.win e (hd.trans_le hle) le_rfl]
    exact sub_le_sub_left (avg_trace_anti e _ hd hle) _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mix
