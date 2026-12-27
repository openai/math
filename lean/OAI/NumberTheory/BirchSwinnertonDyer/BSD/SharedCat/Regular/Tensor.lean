module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Regular.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Regular.Coherence

/-!
# Regular tensor extension
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace BSD.SharedCat.Regular

variable {E C : Type*} [Category* E] [Category* C]
  [Preadditive E] [HasFiniteLimits E]
  [MonoidalCategory E] [SymmetricCategory E] [MonoidalPreadditive E]
  [Abelian C]
  (J : E ⥤ C) [J.Additive] [PreservesFiniteLimits J] [J.Faithful]

/-- Suppose E embeds into C as an epi-generating (not necessarily full)
subcategory presenting every arrow to an object of E locally.
If tensoring in E preserves short exact sequences as seen by C,
then the symmetric monoidal structure extends: C admits a right-exact
symmetric monoidal structure and J admits a braided monoidal structure.
-/
theorem exists_tensor (hs : Spans J) (ht : TensorCondition J) :
    Nonempty (Extension J) := by
  exact make_extension J hs ht

end BSD.SharedCat.Regular

end OAI.NumberTheory.BirchSwinnertonDyer
