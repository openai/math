module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.North
import OAI.NumberTheory.Langlands.ArithmeticShtukas.NorthWork.NorthProof
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.Probe.Closure

/-! # North -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications

public theorem north_law : NorthLaw := by
  exact @NorthWork.north PIT.Forge.DialLaw.proved Probe.Closure.wiresFundingAPI

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve
