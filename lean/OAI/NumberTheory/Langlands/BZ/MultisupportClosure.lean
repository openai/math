module

public import OAI.NumberTheory.Langlands.BZ.Multisupport
import OAI.NumberTheory.Langlands.BZ.LayerPay
import OAI.NumberTheory.Langlands.BZ.HopfTheoryClosure

/-!
# Closure for Multisupport
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

theorem multisupport : AllMultisupport := by
  intro K _
  let := hopfTheory K
  exact LayerPay.slots

end OAI.NumberTheory.Langlands.BZ
