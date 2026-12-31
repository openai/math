module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Foundation
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Foundation.FoundationProof
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Flight.SkyClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.TicketClosure

/-! # Tree foundation on a ray: closure -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium

open LatticeModifications

public theorem foundationLaw : FoundationLaw := by
  have := haveCanvasLaw
  have := haveCastLaw
  have := DayLaw.proved
  have := Flight.SkyAPI.proved
  have := Flight.SkyCalmAPI.proved
  have := Shuttle.ticketLaw
  exact Foundation.proven

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium
