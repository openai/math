module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Bronze.Spiral.Anneal
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.ReactorLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Bronze.Spiral.Alloy.Yaw

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Emission Reservoir Supply DG Probe
open scoped Water CloudYears

public theorem run_reactor
    [WaterLaw] [MintLaw] [DG.RoofLaw] [Probe.PricingAPI]
    [PIT.Forge.DialLaw] [Shuttle.TicketLaw] [GammaWidthLaw] [Mountain.CharterLaw]
    [Cache.Fanfare.EscortLaw] [Cache.PlusLaw] [Test.OperatorLaw] [Test.PianoLaw]
    [Probe.FundingAPI] [Probe.ComparisonAPI]
    (north : NorthLaw)
    (thrust : ThrustLaw)
    {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {A : I → Cloud} [∀ i, QLinear (A i).C] {U : UFrame I} [U.CI]
    {M : Type} [GeneralizedBooleanAlgebra M] {b : Bronze K S A U M}
    (live : b.Active) : b.Reactor := by
  apply Bronze.run live
  intro p
  exact ((Bronze.Spiral.temper p north).and (thrust p)).mono fun a ha =>
    ha.2 (a.alloy p ha.1).some.vented
