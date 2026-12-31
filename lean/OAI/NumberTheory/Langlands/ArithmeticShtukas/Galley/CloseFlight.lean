module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Antenna
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Pawn
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Sheet
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Loft
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.CloseInk
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout.ToolsProof
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePrism
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.Probe.Closure

/-!
# Flight, Wake and Antenna closures
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open LatticeModifications

public theorem certLaw : CertLaw := by
  exact pawned

attribute [local instance]
  havePrismLaw sealLaw PIT.Rollout.tools inkLaw certLaw

public theorem wakeLaw : WakeLaw := by
  exact sheet

public theorem antennaLaw : AntennaLaw := by
  have := wakeLaw
  exact broadcasting

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
