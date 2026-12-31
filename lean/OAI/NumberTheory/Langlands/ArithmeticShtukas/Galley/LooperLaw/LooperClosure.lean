module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Issuer
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Issue
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial

/-! Looper issuance: closure. -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open LatticeModifications

public theorem LooperLaw.proved : LooperLaw := by
  have := PIT.Forge.DialLaw.proved
  exact looperLaw

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
