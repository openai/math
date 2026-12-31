module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.Ward
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.CrossInk
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.SwordProof
import OAI.NumberTheory.Langlands.LatticeModifications.CloseMint
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.CloseInk
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.CloseFlight
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.DG.Db.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout.ToolsProof

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch

open scoped Ac

open DG LatticeModifications PIT SSP Galley

theorem WardAPI.proved : WardAPI := by
  have := Db.law
  have := haveMintLaw
  have := certLaw
  have := antennaLaw
  have := inkLaw
  have := Rollout.tools
  have := swordAPI
  exact wardAPI

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch
