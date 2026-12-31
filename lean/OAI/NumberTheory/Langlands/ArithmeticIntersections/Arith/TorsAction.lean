module

public import OAI.NumberTheory.Langlands.FullSub.ModuleFullSub
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsCat

/-!
# Tensor action on torsion category
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

/-- Good action of the coherent category on an abelian category. -/
structure GoodAction {C : Ac} [Abel C] (S : ActionA C R.C) : Prop extends ActionA.Coherent S where
  rightExact_left (X : C) : (S.left X).RightExact
  rightExact_right (Y : R.C) : (S.right Y).RightExact
  exact_right (Y : R.C) [IsBundle Y] : (S.right Y).Exact

theorem goodAction_sub (P : FullSub R.C) [P.Stable]
    (h : ∀ {X}, P.mem X → ∀ Y, P.mem (X ⊗ₒ Y)) :
    GoodAction (P.action (ActionA.regular R.C) h) where
  toCoherent := P.action_coherent _ (ActionA.regular_coherent _)
  rightExact_left X := P.action_rightExact_left _ X (R.rightExact_left _)
  rightExact_right Y := P.action_rightExact_right _ Y (R.rightExact_right _)
  exact_right Y _ := P.action_exact_right _ Y (R.exact_right _)

variable (R)

/-- Action of the coherent category on torsion by tensoring. -/
def torsAction : ActionA R.Tors R.C :=
  R.torsSub.action (ActionA.regular _) fun {X} (_ : IsTorsion X) Y =>
    inferInstanceAs (IsTorsion (X ⊗ₒ Y))

theorem good_torsAction : GoodAction R.torsAction := goodAction_sub _ _

theorem forget_torsAction (X : R.Tors) (Y : R.C) :
    R.forgetTors (R.torsAction X Y) = R.forgetTors X ⊗ₒ Y := rfl

theorem len_torsAction (X : R.Tors) (Y : R.C) [IsBundle Y] :
    len R.Tors (R.torsAction X Y) = len R.Tors X * R.rk Y := by
  simp [← R.deg_forgetTors, R.forget_torsAction]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
