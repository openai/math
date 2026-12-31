module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon.Policy
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon.Insurance
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.TicketClosure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.Price.BrodyProof
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.StoveProofClosure
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.KiteClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.StationLaw.CloseStation
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare.OvertoneLaw
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.CloseCharter
import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Chamber
import OAI.NumberTheory.Langlands.LatticeModifications.Festival
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.PassportClose
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Propane

/-! # Activation of beacon policies -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon

open LatticeModifications

theorem policyLaw : PolicyLaw := by
  exact @issueLaw
    haveCanvasLaw
    Shuttle.ticketLaw
    DayLaw.proved
    haveCastLaw
    Price.brody_closed
    PIT.Forge.DialLaw.proved
    Cache.stoveLaw
    Probe.Closure.wiresFundingAPI
    (@Sweep.kite_closed Probe.Closure.wiresPricingAPI
      (@CanvasLaw.roof haveCanvasLaw))
    Cache.StationLaw.proved
    Cache.Fanfare.OvertoneLaw.proved
    Mountain.CharterLaw.proved
    Cleaver.takerLaw
    skitLaw
    Glow.passportLaw
    (by
      intro K _ ι S U _ Z _ t o x m h g τ p s _ ready valid radiant pos
      exact ready.incandescent valid radiant pos)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Beacon
