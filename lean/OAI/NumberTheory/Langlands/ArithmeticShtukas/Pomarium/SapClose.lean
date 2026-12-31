module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.SapGoal
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.ResinClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Sap.Flow
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.PlusLaw.CloseOpening
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.TicketClosure

/-! Activation of Sap from Resin and station laws. -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium

open LatticeModifications

public theorem sapLaw : SapLaw := by
  have := Shuttle.ticketLaw
  have := Cache.PlusLaw.proved
  have := resinLaw
  exact Sap.sapLaw

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium
