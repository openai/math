module

public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.QLinear.QLinear

/-!
# Single retraction after extension: interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Exchange

open scoped Ac

/-- A monomorphism gets a retraction after an exact, length preserving tensor extension. -/
class Law : Prop where
  retract {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C] [QLinear C]
    {Y X : C} (i : Mor Y X) (hi : i.Monic) :
    ∃ (D : Ac.{0}) (_ : Tensor D) (_ : Abel D) (_ : Measured D) (_ : TensorMeasured D)
      (F : TFun C D) (g : Mor (F X) (F Y)),
      F.Exact ∧ (∀ Z, len D (F Z) = len C Z) ∧ F.map i ≫ₐ g = aid _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Exchange
