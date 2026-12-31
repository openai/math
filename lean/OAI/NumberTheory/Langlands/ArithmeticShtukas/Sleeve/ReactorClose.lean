module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.ReactorLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.ReactorProof
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.ThrustClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.NorthClose
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.TicketClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.GammaClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.CloseCharter
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.EscortLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.PlusLaw.CloseOpening
import OAI.NumberTheory.Langlands.LatticeModifications.Test.PricingClosure
import OAI.NumberTheory.Langlands.Probe.Closure

/-! # Reactor closure -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Emission

public theorem reactor_law : ReactorLaw := by
  unfold ReactorLaw
  intro _ _ _ _
  have := PIT.Forge.DialLaw.proved
  have := Shuttle.ticketLaw
  have := gammaWidthLaw
  have := Mountain.CharterLaw.proved
  have := Cache.Fanfare.EscortLaw.proved
  have := Cache.PlusLaw.proved
  have := Test.operatorLaw
  have := Test.pianoLaw
  have := Probe.Closure.wiresFundingAPI
  have := Probe.Closure.wiresComparisonAPI
  intro K _ I S A _ U _ M _ b live
  exact run_reactor north_law thrust_law live
