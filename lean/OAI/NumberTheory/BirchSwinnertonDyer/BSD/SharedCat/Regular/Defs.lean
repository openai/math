module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TensorBasic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Regular tensor extension, interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace BSD.SharedCat.Regular

/-- Every arrow into an object from the subcategory comes locally,
i.e. after an epi cover, from the subcategory. -/
def Spans {E C : Type*} [Category* E] [Category* C] (J : E ⥤ C) : Prop :=
  ∀ ⦃X A⦄ (f : X ⟶ J.obj A), ∃ (B : E) (p : J.obj B ⟶ X) (g : B ⟶ A),
    Epi p ∧ p ≫ f = J.map g

variable {E C : Type*} [Category* E] [Category* C]
  [Preadditive E] [HasFiniteLimits E]
  [MonoidalCategory E] [SymmetricCategory E] [MonoidalPreadditive E]
  [Abelian C]
  (J : E ⥤ C) [J.Additive] [PreservesFiniteLimits J] [J.Faithful]

/-- Tensoring in E (on the right, say) preserves short exact sequences,
where exactness is measured after mapping into C. -/
def TensorCondition : Prop :=
  ∀ (X : E) (s : ShortComplex E), (s.map J).ShortExact →
    ((s.map (tensorRight X)).map J).ShortExact

/-- Extension of the symmetric monoidal structure to C. -/
structure Extension where
  [monoidal : MonoidalCategory C]
  [symmetric : SymmetricCategory C]
  [rightExact : TensorRightExact C]
  [braided : J.Braided]

end BSD.SharedCat.Regular

end OAI.NumberTheory.BirchSwinnertonDyer
