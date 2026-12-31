module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.SlotLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Furnish
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.InflationLaw.CloseInflation
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.ArchLaw.Warm
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Laureate.LaureateProof
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.CloseFlight
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.CloseInk
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.CloseWinch
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePrism
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rollout.ToolsProof
import OAI.NumberTheory.Langlands.Probe.Closure

/-!
# Slot activation
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications

open Galley

attribute [local instance]
  ArchLaw.proved Laureate.laureateLaw antennaLaw certLaw wakeLaw inkLaw strapLaw InflationLaw.proved
  havePrismLaw sealLaw PIT.Rollout.tools

public theorem SlotLaw.proved : SlotLaw := by
  constructor
  intro K _ _ S r a o e g u _ _ s d x _ _ _ ax h wx
  exact furnish wx h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
