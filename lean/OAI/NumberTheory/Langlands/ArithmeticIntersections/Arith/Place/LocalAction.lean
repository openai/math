module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsAction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalCat

/-!
# Tensor action on local torsion category
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} (v : Place R)

/-- Action of the coherent category on local torsion by tensoring. -/
def torsAction : ActionA v.Tors R.C :=
  v.torsSub.action (ActionA.regular _) fun h => IsLocal.tensor_right h

theorem good_torsAction : GoodAction v.torsAction := goodAction_sub _ _

theorem forget_torsAction (X : v.Tors) (Y : R.C) :
    v.forget (v.torsAction X Y) = v.forget X ⊗ₒ Y := rfl

theorem len_torsAction (X : v.Tors) (Y : R.C) [IsBundle Y] :
    Langlands.len v.Tors (v.torsAction X Y) = Langlands.len v.Tors X * R.rk Y := by
  simp [← v.len_forget, v.forget_torsAction, len, div_mul_eq_mul_div]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
