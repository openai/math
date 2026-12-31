module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.LanceLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Lance
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ResizeClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.CloseInk
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePrism
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.DG.Db.Closure
import OAI.NumberTheory.Langlands.Probe.Closure

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open DG LatticeModifications Emission

attribute [local instance]
  enlargeOk shrinkOk inkLaw
  Db.law havePrismLaw sealLaw DayLaw.proved

public theorem lanceOk : LanceLaw := by
  exact lance

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
