module

public import OAI.NumberTheory.Langlands.BZ.LengthTheory
import OAI.NumberTheory.Langlands.BZ.LengthProof
import OAI.NumberTheory.Langlands.BZ.BasicTheoryClosure
import OAI.NumberTheory.Langlands.BZ.PairTheoryClosure
import OAI.NumberTheory.Langlands.BZ.GridTheoryClosure

/-!
# Closure for LengthTheory
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

theorem lengthTheory : AllLengthTheory := by
  intro K _
  let := basicTheory K
  let := pairTheory K
  let := gridTheory K
  exact length_of_grid

end OAI.NumberTheory.Langlands.BZ
