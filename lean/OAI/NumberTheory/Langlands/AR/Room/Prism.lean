module

public import OAI.NumberTheory.Langlands.AR.Room
public import OAI.NumberTheory.Langlands.AR.Basic
public import OAI.NumberTheory.Langlands.Win.Room.WinRoomBasic
public import OAI.NumberTheory.Langlands.Prism.Prism

/-!
# Prism in an arithmetic room

The rectangles are specialized subobjects.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR.Room

variable {I : Type} {n : I → ℝ} {R : AR n} {S : R.Stationary}
  {v : I} {X : R.C} (Q : R.Room S v X)

/-- The prism for an arithmetic room. -/
def prism : Prism (Sb (R.gen X)) (0 : Q) where
  rect w U := Q.win w (R.sp v U _ _)
  rect_mono w _ _ h := (Q.win w).monotone (R.sp_mono v h _ _)
  rk_rect w U := by
    rw [← mul_right_inj' w.property.ne', Q.len_win, R.rk_sp,
      sub_zero, max_eq_left w.property.le]
  layer_rect {w a t} h U := by
    have hl : 0 ≤ 0+a := by simpa using h.nonneg
    have hm : 0+a ≤ t.val+a := by simpa using t.property.le
    have hr : t.val+a ≤ w := by rw [add_comm]; exact h.end_le
    rw [Q.layer_win_eq_iff h, S.move_sp, (R.sp_strict v U).pull (hl.trans hm) hr,
      (R.sp_strict v U).push hl hm]
  mass := by rw [Q.mass, Sb.rk_top]

theorem prism_rect (w : PosReal) (U : Sb (R.gen X)) :
    Q.prism.rect w U = Q.win w (R.sp v U _ _) := rfl

theorem prism_strip (a b : ℝ) (U : Sb (R.gen X)) :
    Q.prism.strip a b U = Q.lift (R.sp v U a b) := by
  rw [Prism.strip]
  split
  · rw [prism_rect, Q.val_win, ← Q.lift_move, S.move_sp]
    change Q.lift (R.sp v U (0+a) (b-a+a)) = _
    rw [zero_add, sub_add_cancel]
  · rename_i h
    exact (Q.lift_of_ge (sub_nonpos.mp (not_lt.mp h)) _).symm

theorem defect_eq_strip (U V : Sb (R.gen X)) (a b : ℝ) :
    R.defect v U V a b =
      rk (Q.prism.strip a b U ⊓ Q.prism.strip a b V) -
      rk (Q.prism.strip a b (U ⊓ V)) := by
  rw [prism_strip, prism_strip, prism_strip, ← Q.lift_inf, Q.rk_lift, Q.rk_lift,
    add_sub_add_left_eq_sub, R.defect_eq]

end OAI.NumberTheory.Langlands.AR.Room
