module

public import OAI.NumberTheory.Langlands.BZ.SupportTheory
import OAI.NumberTheory.Langlands.BZ.HopfTheoryClosure
import OAI.NumberTheory.Langlands.BZ.SupportProof

/-!
# Closure for SupportTheory
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

theorem supportTheory : AllSupportTheory := by
  intro K _
  let := hopfTheory K
  exact supportTheory_of_hopf

end OAI.NumberTheory.Langlands.BZ
