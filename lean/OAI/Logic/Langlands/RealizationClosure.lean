module

public import OAI.NumberTheory.Langlands.CutsRealization
import OAI.NumberTheory.Langlands.PP.Realizes

/-!
# Existence of realizations
-/

namespace OAI.Logic.Langlands

open NumberTheory.Langlands

universe u

public instance hasRealizations : HasRealizations.{u} where
  realizes S := ⟨S.cat, inferInstance, S.wire, ⟨S.realization⟩⟩

end OAI.Logic.Langlands
