module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Liberty
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Rays
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.ShineTheorem
import OAI.NumberTheory.Langlands.DG.DeepClose
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.DialLaw.CloseDial
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Wheeling
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.DefectClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.DefectMeshClosure
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseMint
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePack
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.TicketClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.AngleClose
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.ServiceClose
import OAI.NumberTheory.Langlands.LatticeModifications.ClosePush
import OAI.NumberTheory.Langlands.LatticeModifications.Test.PricingClosure
import OAI.NumberTheory.Langlands.RFClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SunnyClosure
import OAI.NumberTheory.Langlands.Probe.Closure

/-!
# Lamp closure
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open LatticeModifications

attribute [local instance]
  DG.roofLaw
  PIT.Forge.DialLaw.proved
  PIT.Forge.wheelLaw
  Collapse.defectTheorem
  Collapse.defectMeshTheorem
  DayLaw.proved
  haveCastLaw
  haveMintLaw
  haveCoinLaw
  havePackLaw
  sealLaw
  Shuttle.ticketLaw
  Sweep.fade_closed
  Teller.Close.angle
  Teller.Close.deposit
  havePushLaw
  Test.operatorLaw
  Test.pianoLaw
  Test.tariffLaw
  Test.rfLaw
  PIT.ReliefAPI.byGlimmer
  PIT.GlimmerAPI.proved

public theorem liberty : Liberty := by
  apply liberty_criterion
  intro _ I A _ T x r S d p q K t _
  refine Day.Festival.freedom (t.square (fun v h => ?_)) shine
  exact Day.Pose.player t.twin.rhs _ h (Day.Pose.rollout t.twin.rhs t.twin.rhs.still)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow
