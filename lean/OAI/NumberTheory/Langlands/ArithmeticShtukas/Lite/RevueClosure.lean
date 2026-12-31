module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite.Revue
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite.Launcher
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite.Gala
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Arch.ServiceAPI.ServiceClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.MotionKitClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SSP.ArenaAPI.ArenaClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.CloseFlight
import OAI.NumberTheory.Langlands.DG.Db.Closure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.CloseInk
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePrism
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout.ToolsProof

/-!
# Lite activation of Revival and Revue APIs
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite

open LatticeModifications

open scoped MotionKit

public theorem RevivalAPI.proved : RevivalAPI := by
  have := Emission.bareDepotLaw
  have := motionKit
  have := BUP.Law.proved
  have := Arch.ServiceAPI.proved
  exact revival

public theorem RevueLaw.proved : RevueLaw := by
  have := RevivalAPI.proved
  have := SSP.ArenaAPI.proved
  have := DG.Db.law
  have := havePrismLaw
  have := Galley.inkLaw
  have := Galley.wakeLaw
  have := PIT.Rollout.tools
  exact revue
