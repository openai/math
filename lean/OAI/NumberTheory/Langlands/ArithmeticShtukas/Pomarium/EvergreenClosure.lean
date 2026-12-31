module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Evergreen
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Install
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.FoundationClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.SapClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.BranchClose
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.TicketClosure

/-! # Path interchange -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium

open LatticeModifications

public theorem evergreenLaw : EvergreenLaw := by
  have := haveCanvasLaw
  have := haveCastLaw
  have := DayLaw.proved
  have := Shuttle.ticketLaw
  have := foundationLaw
  have := sapLaw
  have := branchLaw
  exact grows

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium
