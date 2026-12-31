module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Sight
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.CloseSight
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast

/-! Brewing closure -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
open LatticeModifications

public theorem BrewLaw.proved : BrewLaw := by
  exact @brewLaw haveCastLaw haveCanvasLaw PIT.bareHand DayLaw.proved
