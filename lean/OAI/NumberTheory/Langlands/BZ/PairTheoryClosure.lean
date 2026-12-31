module

public import OAI.NumberTheory.Langlands.BZ.HopfTheory
import OAI.NumberTheory.Langlands.SmRep.SmUniform

/-!
# Closure for PairTheory
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

theorem pairTheory : AllPairTheory :=
  fun _ _ => ⟨fun h => h.admissible_prod_mgl⟩

end OAI.NumberTheory.Langlands.BZ
