module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateSystem
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.GrowShear

/-!
# Evaluated pushforwards on windows
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

open scoped Ac

variable {R : Arith} [LMS.RevalueAPI.{0}] {v : R.Place}
  (e : v.Eval) (a b : ℝ) (A B : Row R.B) (f : Mor A.bdl.obj B.bdl.obj)

lemma push_shear (X : Sb (v.reduce a b A.bdl.obj)) (hab : a ≤ b) :
    let x := e.pt (v.grow a b A.bdl X)
    let y := e.pt (v.grow a b B.bdl (((v.reduce a b).map f).push X))
    let z := e.system.sum (A.bdl_same B) x (BT.shift 0 a)
    e.system.sum (A.bdl_same B) x y =
      z ⊔ e.system.act (.shear (A.bdl_same B) f) z := by
  dsimp only
  rw [← e.pt_scalarLat (A := B), e.sum_pt, e.sum_pt, e.act_pt, ← e.pt_sup]
  refine congrArg _ ?_
  have h := v.grow_push_shear a b A.bdl B.bdl f X ⊥
  rw [bot_sup_eq, grow_bot, min_eq_left hab] at h
  exact h

lemma push_grow_mono (hab : a ≤ b) {X Y : Sb (v.reduce a b A.bdl.obj)}
    (h : e.pt (v.grow a b A.bdl X) ≤ e.pt (v.grow a b A.bdl Y)) :
    e.pt (v.grow a b B.bdl (((v.reduce a b).map f).push X)) ≤
      e.pt (v.grow a b B.bdl (((v.reduce a b).map f).push Y)) := by
  apply And.right (a := e.pt (v.grow a b A.bdl X) ≤ e.pt (v.grow a b A.bdl Y))
  rw [← e.system.sum_le_sum (A.bdl_same B),
    e.push_shear _ _ _ _ _ _ hab, e.push_shear _ _ _ _ _ _ hab]
  exact sup_le_sup (e.system.sum_mono _ h le_rfl)
    (e.system.act_mono _ (e.system.sum_mono _ h le_rfl))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
