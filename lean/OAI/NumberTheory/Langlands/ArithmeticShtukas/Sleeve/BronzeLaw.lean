module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.BronzeHull
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Bronze.BronzeFuel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Kerf.Jaw

/-!
# Two bronze plaques

At a pair of static stations with enough common authority, any
discrepancy with the mass bound has a strictly tighter bound.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Supply PIT Emission Cache Mountain
open Reservoir _root_.CategoryTheory

section
variable [Serre.Available.{0}] [Wires.ExtensionKit.{0,0}]
variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
  {A : I → Cloud} [∀ i, QLinear (A i).C] {U : UFrame I} {M : Type}

namespace Bronze

variable (b : Bronze K S A U M)

def Bound (w : Width) (q : ℝ) : Prop :=
  ∀ v, |b.baseFee w v| ≤ q * ((b.baseX.dial w).price UpperHalfPlane.I).mass v

abbrev jaw (τ : Mountain.Task M) : Kerf.Jaw K S A U M where
  x := b.x
  t := b.t
  m := b.m
  cfg := b.cfg
  recipe w := (b.g w τ).recipe
  Ω := τ.mask
  σ := b.o.strait τ.a
  center := b.o.Y.slice UpperHalfPlane.I
  ζ := b.o.moon τ
  yy := b.feeY

variable [GeneralizedBooleanAlgebra M] [MintLaw] [DG.RoofLaw] [Probe.PricingAPI] [Brew]

structure Active : Prop extends b.Hull where
  fuel : b.Fuel
  guard : ∀ τ, b.attend τ → 0 < τ.a → (b.jaw τ).Guard

end Bronze
end

def BronzeLaw : Prop :=
  ∀ [Serre.Available.{0}] [Wires.ExtensionKit.{0,0}] [MintLaw] [DG.RoofLaw]
    [Probe.PricingAPI] [Brew]
    {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {A : I → Cloud} [∀ i, QLinear (A i).C] {U : UFrame I} [U.CI]
    {M : Type} [GeneralizedBooleanAlgebra M]
    {b c : Bronze K S A U M},
    b.Active → c.Active → b.Pairs c → c.Pairs b →
      ∀ w, b.Bound w 1 → ∃ q < 1, b.Bound w q
