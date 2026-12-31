module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Reactor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.BronzeLaw

/-! # Local law -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Emission
open scoped Water

def ReactorLaw : Prop :=
  ∀ [WaterLaw] [MintLaw] [DG.RoofLaw] [Probe.PricingAPI]
    {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {A : I → Cloud} [∀ i, QLinear (A i).C] {U : UFrame I} [U.CI]
    {M : Type} [GeneralizedBooleanAlgebra M] {b : Bronze K S A U M},
    b.Active → b.Reactor
