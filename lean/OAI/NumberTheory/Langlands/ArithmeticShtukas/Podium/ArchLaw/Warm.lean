module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Ops
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Operate
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.TicketClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.LooperLaw.LooperClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.BrewLaw.BeakerClosure

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications

theorem ArchLaw.proved : ArchLaw := by
  have := Emission.bareDepotLaw
  have := Shuttle.ticketLaw
  have := Galley.LooperLaw.proved
  have := Galley.BrewLaw.proved
  exact archLaw

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
