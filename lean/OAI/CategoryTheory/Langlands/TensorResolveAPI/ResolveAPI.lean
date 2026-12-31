module

public import OAI.NumberTheory.Langlands.AF.ResolveDefs
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.MonoidalStructure
public import OAI.NumberTheory.Langlands.TensorSb
public import OAI.NumberTheory.Langlands.TensorTransformations

/-!
# Extending tensor structures across resolutions

In a resolution by an additive monoidal category such that both tensorings send
SES to right exact sequences (after mapping into the abelian category), the abelian
category inherits a right-exact tensor structure. Also, a right-exact functor can
be promoted to a monoidal functor by checking on the resolution.
-/

public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

class TensorResolveAPI : Prop where
  tensor {C D : Ac.{0}} [Tensor C] [Abel D] {i : AF C D} (hi : i.Resolves)
    (left : ∀ X, i.RelRightExact ((tLeft X).seq i))
    (right : ∀ X, i.RelRightExact ((tRight X).seq i)) :
    ∃ _ : Tensor D, TensorRightExact D ∧ Nonempty i.Monoidal
  promote {C D E : Ac.{0}} [Tensor C] [Tensor D] [Tensor E] [Abel D] [Abel E]
    [TensorRightExact D] [TensorRightExact E]
    {i : TFun C D} (hi : i.Resolves)
    {F : TFun C E} {G : AF D E} (hG : G.RightExact)
    (e : AI (i.toAF.seq G) F.toAF) :
    ∃ (m : G.Monoidal) (a : TI (i.seq m.promote) F), a.toAI = e

end OAI.CategoryTheory.Langlands
