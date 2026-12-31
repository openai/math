module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.InflationLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.InflationProof
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.LanceClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ResizeClosure

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications

attribute [local instance] Galley.lanceOk Emission.reroleOk

public theorem InflationLaw.proved : InflationLaw := by
  exact inflationLaw

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
