module

public import OAI.NumberTheory.Langlands.ActionA.ModData
public import OAI.NumberTheory.Langlands.TensorPP.TensorPP
public import OAI.NumberTheory.Langlands.OfCategory
public import OAI.NumberTheory.Langlands.AF.SubquotDense

/-!
# Realizing cylinder operations by module-category actions

Theorem interface. Analogous to `TensorRealization`, but without interchange.
-/

@[expose] public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

universe u

/-- Realization by module-category actions. -/
class ActionRealization : Prop where
  exists_action {C D : Ac.{u}} [Tensor C] [Abel D] {F : AF C D}
    (d : F.SubquotDense) (T : TensorPP F.pp.toRawPP) :
    ∃ (S : ActionA D C) (m : (ActionA.regular C).ModData S F),
      S.Coherent ∧ (∀ Y, (S.right Y).Exact) ∧
      ∀ (Y : C) {X : C} (p : Sb (F X)),
        T.cyl Y p = (m.move X Y).hom.push ((S.right Y).sub p)

end OAI.CategoryTheory.Langlands
