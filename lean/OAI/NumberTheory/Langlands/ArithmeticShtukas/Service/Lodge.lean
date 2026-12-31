module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.StarPower
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.LandDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Coupon

/-!
Uniform lag lodge rate and honoring.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply Emission

variable {L : Ac.{0}} [Tensor L]
variable [Serre.Available.{0}]
variable {P : Nat.Primes} {D : Depot L}

namespace Service

variable (Q : Service g.setup L P)

structure Lights (P : Nat.Primes) (A B : Face) (X : Col → g.clock.Color) : Prop where
  sub : A ⊆ B
  slots : A.slots.card = 1
  range : ∀ a ∈ B, g.d.Range g.clock (Real.log P) (X a)
  spans : Function.Surjective (StarPower.polar X A)

def nearLights (B : Face) (X : Col → g.clock.Color) : Filter (Col → g.clock.Color) :=
  comap (fun Y => (fun a : B => Y a)) (𝓝 (fun a : B => X a))

def LagLodge (a : Q.film.Tariff D) : Prop :=
  ∀ {A B X}, Lights (g := g) P A B X →
    ∃ M, ∀ᶠ Y in nearLights (g := g) B X, ∀ k w, 0 ≤ k → 1 ≤ w →
      a.Coupon (g.clock.totalDim / 2) M A B (g.plainLag Q.scope k Y) w

end Service

end OAI.NumberTheory.Langlands.ArithmeticShtukas
