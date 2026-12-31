module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.Income
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.ProveIncome
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout.ToolsProof
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePrism
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.BrewLaw.BeakerClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.CloseInk
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.CloseWinch
import OAI.NumberTheory.Langlands.Probe.Closure

/-!
# Dace: Income closure
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace

open LatticeModifications


theorem IncomeLaw.proved : IncomeLaw := by
  have := DG.roofLaw
  have := Galley.inkLaw
  have := Galley.BrewLaw.proved
  have := PIT.Rollout.tools
  have := sealLaw
  have := havePrismLaw
  have := Galley.winchLaw
  exact incomeLaw

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
