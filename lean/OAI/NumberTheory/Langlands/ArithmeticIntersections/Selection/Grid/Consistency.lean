module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Selector
public import OAI.NumberTheory.Langlands.EntropyGate
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-! # Elementary consistency formulas -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Grid

open Lab Filter EN

variable {K L : LabelKit} (R : Grid K L) {G : Geo L} {A B : Lab K}

theorem consistent_zero (A : Lab K) :
    R.Consistent (G := G) (A := A) (fun _ => 0) :=
  .of_forall fun _ => by rw [zero_tens_zero, push_zero]

theorem consistent_warm {x : ∀ t, State G (R.part t A)} (hx : R.Consistent x) (s : ℝ) :
    R.Consistent (fun t => warm (x t) s) :=
  hx.mono fun _ h => by rw [← warm_tens, push_warm, h]

theorem consistent_push {x : ∀ t, State G (R.part t A)} (hx : R.Consistent x) (e : Gate A B) :
    R.Consistent (fun t => push ((R.part t).gate e) (x t)) := by
  refine hx.mono fun d h => ?_
  have l : (R.combine d A).trans ((R.part _).gate e) =
      (((R.part _).gate e).prod ((R.part _).gate e)).trans (R.combine d B) :=
    Gate.ext fun _ => R.combine_gate ..
  rw [← push_prod, ← push_trans, ← l, push_trans, h]

theorem combine_shuffle (A B : Lab K) (d : Slice) :
    (((R.part _).mul A B).prod ((R.part _).mul A B)).trans (R.combine d _) =
      (Gate.shuffle _ _ _ _).trans
        (((R.combine d A).prod (R.combine d B)).trans ((R.part _).mul A B)) :=
  Gate.ext fun _ => R.combine_pair ..

theorem consistent_tens_iff (x : ∀ t, State G (R.part t A))
    (y : ∀ t, State G (R.part t B)) :
    R.Consistent (fun t => push ((R.part t).mul A B) (x t ⊗ₑ y t)) ↔
      R.Consistent x ∧ R.Consistent y := by
  unfold Consistent
  rw [← eventually_and]
  refine eventually_congr (.of_forall fun d => ?_)
  rw [← push_prod, ← push_trans, combine_shuffle, push_trans, push_shuffle, push_trans,
    push_prod, push_inj, tens_inj]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Grid
