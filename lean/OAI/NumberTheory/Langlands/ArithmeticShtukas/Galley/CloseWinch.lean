module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Winch
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Strap
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Shroud
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Bridgework
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.CloseInk
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.CloseFlight
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout.ToolsProof
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePrism
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.DG.Db.Closure

/-!
# Winch closure
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley

open LatticeModifications

attribute [local instance]
  havePrismLaw sealLaw PIT.Rollout.tools inkLaw DG.Db.law
  certLaw wakeLaw antennaLaw

public theorem winchLaw : WinchLaw := by
  exact shrouded

public theorem strapLaw : StrapLaw := by
  have := winchLaw
  exact strapped

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
