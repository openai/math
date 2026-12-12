module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.ArithmeticCharts.AdelicCosts
public import OAI.AlgebraicGeometry.ZilberPink.Transport.ArithmeticCharts.Coordinates
import OAI.AlgebraicGeometry.ZilberPink.Availability.ScaleBounds

/-!
Economical rain: archimedean cost at picks on the k^γ scale,
mean on the X scale, up to standard natural factors.

This uses the chart conditions for transport.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Transport.Transit.Maps

open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds.PuiseuxBounds HodgeBounds.CompositeHeights
open Arith Port
open VolumeComparison.Puiseux

open Nonstandard

section

variable [M : World] [Arith M]

abbrev gain (S : Scale) := S.k ^ S.γ

def LocalCostBound (S : Scale) (r : ★ AdelicCost) : Prop :=
  ∃ N : ★ ℕ, Standard N ∧
    ☆(Sight ⬡(movesAt S) ⬡(S.X) ⬡(gain S) r N)

variable {S : Scale}

theorem X_ONE (g : S.Good) : 1 ≤ S.X :=
  (le_add_of_nonneg_right g.k.log.nonneg).trans g.log

theorem gain_one (g : S.Good) : 1 ≤ gain S :=
  Subpower.lt_rpow (Limited.one.subpower g.k) g.k g.γ_pos |>.le

end

namespace LocalCostBound

theorem add : ∀ᵂ M, ∀ {S : Scale} {r t : ★ AdelicCost}, LocalCostBound S r → LocalCostBound S t →
    LocalCostBound S ☆(r+t) := by
  eventually M =>
  rintro S r t ⟨m,bm,a⟩ ⟨n,bn,b⟩
  exact ⟨m+n,bm.add bn,by transfer [a,b]; exact a.add b⟩

theorem nsmul : ∀ᵂ M, ∀ {S : Scale} {n : ★ ℕ} {r : ★ AdelicCost}, Standard n → LocalCostBound S r →
    LocalCostBound S ☆(n • r) := by
  eventually M =>
  rintro S n r bn ⟨m,bm,a⟩
  exact ⟨n*m,bn.mul bm,by transfer [a]; exact a.nsmul n⟩

theorem lit : ∀ᵂ M, ∀ {S : Scale}, S.Good → LocalCostBound S ☆(lamp) := by
  eventually M =>
  intro S g
  refine ⟨1,standard_one,?_⟩
  transfer [X_ONE g, gain_one g]
  exact sightLamp ‹_› ‹_›

theorem tariff : ∀ᵂ M, ∀ {S : Scale}, S.Good →
    ∀ {n N : ★ ℕ}, Standard N → 0 < n → sLog n ≤ N * S.X → LocalCostBound S ☆(weight n) := by
  eventually M =>
  intro S g n N b pos cost
  refine ⟨N,b,?_⟩
  have posY := zero_le_one.trans (gain_one g)
  transfer [posY,pos,cost]
  exact sightWeight posY pos cost

theorem petals : ∀ᵂ M, ∀ {S : Scale}, S.Good →
    ∀ {z : ★ qbar}, ☆(algebraMap qbar ℂ z) ∈ S.K → LocalCostBound S ☆(petal z) := by
  eventually M =>
  intro S g z h
  refine ⟨1,standard_one,?_⟩
  have posY := zero_le_one.trans (gain_one g)
  have cost := g.height h
  have bound (φ : ★ Move) (m : ☆(φ ∈ ⬡(movesAt S))) :
      cnorm ☆(φ (algebraMap qbar ℂ z)) ≤ sExp (gain S) := by
    obtain ⟨p,e⟩ := ‡move_taken m
    have ok := g.bound h p
    transfer [e,ok]
    rw [← e]
    exact ok
  transfer [posY,cost,bound]
  exact sightPetal posY z cost bound

end LocalCostBound

end OAI.AlgebraicGeometry.ZilberPink.Transport.Transit.Maps
