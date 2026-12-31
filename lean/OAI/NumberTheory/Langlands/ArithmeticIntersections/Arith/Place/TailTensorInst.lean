module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalCoreInst
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TailUnit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
public import OAI.CategoryTheory.Langlands.TailTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.LocalProfile

/-!
# Tail tensor on an arithmetic local model
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open CategoryTheory.Langlands

open scoped Ac

variable {R : Arith} (v : Place R) [v.Central] [SlopeTensor R]

instance : TailTensor v.Tors where
  rightExact X := by
    intro Y Z W f g hf hg
    exact R.rightExact_left (v.forget X) (f := v.forget.map f) (g := v.forget.map g) hf hg
  tau_tensor := v.tau_tensor
  profile_tensor e X Y t := by
    let e' : v.Eval := e
    change e'.length.profile _ _ = e'.length.profile _ _ * e'.length.profile _ _
    rw [e'.profile_eq_slope, e'.profile_eq_slope, e'.profile_eq_slope]
    exact e'.slope_tensor (v.forget X) (v.forget Y) t
  unit := v.formal R.unit
  evlen_unit e := by
    let e' : v.Eval := e
    change e'.length (v.tailT 1 (tUnit R.C)) = _
    simp [eval_tailT]
  winTail d X := v.tailUnit d (v.forget X)
  winTail_epi d X := (v.isTail_unit d (v.forget X)).epic
  winTail_exact d X := v.isTail_exact_T (v.isTail_unit d (v.forget X))
  winTail_nat d _ _ f := v.tailUnit_nat d (v.forget.map f)
  winTail_triangle d X Y := v.tailUnit_triangle d (v.forget X) (v.forget Y)
  winTail_down h X := v.tailUnit_drop h (v.forget X)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
