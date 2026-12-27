module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.HomFiniteImpl.HomFiniteImpl

/-!
# Finite generation of Hom (API)
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.GS

variable {K : Type} [Field K]

theorem hom_finite (G H : GS K) [G.IsAV] [H.IsAV] :
    Module.Finite ℤ (G ⟶ H) := by
  exact HomFiniteImpl.hom_finite G H

theorem hom_isAddTorsionFree (G H : GS K) [G.IsAV] [H.IsAV] :
    IsAddTorsionFree (G ⟶ H) := by
  exact HomFiniteImpl.hom_isAddTorsionFree G H

attribute [instance] hom_finite hom_isAddTorsionFree

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
