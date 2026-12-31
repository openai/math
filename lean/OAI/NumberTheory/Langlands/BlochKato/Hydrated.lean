module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Fleet
public import OAI.NumberTheory.Langlands.BlochKato.SR.Tickets
public import OAI.NumberTheory.Langlands.BlochKato.EngineCore
public import OAI.Analysis.Langlands.Age.Score.Compatible

/-!
# Legendre hydration and the engine-to-layer interface

Paper 9. This file defines:
* `Engine.Hydrated`: Legendre ingredient in the engine construction.
* `Engine.device`: device for SR, based on a front plan and a small-score
  projection. Also specify unit conversion.
* `SR.Navigation`: the transfer statement, that devices coming from
  hydrated engines (and empty relative baseline) are `Device.Ripe`,
  and that the latter class satisfies Legendre completeness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open _root_.MeasureTheory Lab EN SR

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {A : Lab finiteKit}

/-- Entrywise supported. -/
def Script.Wrapped (σ : Script B.D A) (f : TimeGroup G → ℝ) : Prop :=
  ∀ a b, ∃ C : ℝ, ∀ z, |σ.rel z a b| ≤ C * f z

namespace Engine

variable (E : Engine B)

/-- Squared thermal norm in engine units. -/
def strength (σ : Script B.D A) (z) :=
  dist ((σ.rel z).state E.X) 0 ^ 2

/-- Thermal J increment. -/
def readInc (σ : Script B.D A) (x y : State E.X A) (z : TimeGroup G) : ℝ :=
  E.rel.J y (σ.rel z) z - E.rel.J x (σ.rel z) z


/-- Hydration witness. Eyes recovered weak-*, strengths uniformly. -/
structure Tank (P : Plan E.remote A) (c : ℝ)
    (F : Fleet B.score (TimeGroup.kappa G) id (State E.X A)) : Prop where
  ready : F.Ready (E.obj P) c (c ^ 2 * E.cost P)
  sees {f} : Paper B.score f →
    F.Sees f (fun x y z => (c * E.rel.δ x y (f z) z) ^ 2)
  swims {f} : Paper B.score f → ∀ {σ : Script B.D A},
    σ.Valid → σ.relOnly = σ → σ.Wrapped f →
    F.Swims f (fun z => c ^ 2 * E.strength σ z) 0
      (c ^ 2 * E.cost { P with rel := σ })
      (fun x y z => c ^ 2 * E.readInc σ x y z)

/-- Hydration: simultaneous recovery of the grade deck of any valid
plan with empty relative reference, of solar distances, and of
the plan's thermal variants on any test tile, through a fleet of mints. -/
def Hydrated : Prop :=
  ∀ {A} (P : Plan E.remote A), P.Valid → P.rel = 0 →
  ∀ c : ℝ, 0 < c → ∃ F, E.Tank P c F

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Engine device. -/
@[instance_reducible]
def device (R : Spectrum ι) (q : G →ₜ* R.G) (P : Plan E.remote A)
    (c : ℝ) (hc : 0 < c) : Device R where
  X := State E.X A
  d := E.obj P
  scale := c
  scale_pos := hc
  χ := c ^ 2 * E.cost P
  Ω := TimeGroup G
  μ := TimeGroup.kappa G
  label := TimeGroup.map q
  solar g x y z :=
    let t := g (TimeGroup.map q z)
    c * E.rel.δ x y t z / t
  Hot g N ε χ b :=
    ∃ σ : Script B.D A,
      σ.Valid ∧ σ.relOnly = σ ∧ σ.Wrapped (fun z => g (TimeGroup.map q z)) ∧
      (∀ᵐ z ∂TimeGroup.kappa G, let r := TimeGroup.map q z
        |c ^ 2 * E.strength σ z - g r ^ 2 * N r| ≤ ε * g r ^ 2) ∧
      χ ≤ c ^ 2 * E.cost { P with rel := σ } ∧
      b = (fun x y z => c ^ 2 * E.readInc σ x y z / g (TimeGroup.map q z))

end Engine

namespace SR

/-- Legendre transfer statement. -/
structure Navigation : Prop where
  ripe {ι : Type} [Fintype ι] [DecidableEq ι] (R : Spectrum ι)
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [T2Space G] [SecondCountableTopology G]
    {B : Surface G} {A : Lab finiteKit} {E : Engine B}
    (q : G →ₜ* R.G) (hq : Function.Surjective q) :
    B.score.Sound → R.M.Compatible B.score q hq → E.Hydrated →
    ∀ P : Plan E.remote A, P.Valid → P.rel = 0 →
      ∀ c hc, (E.device R q P c hc).Ripe
  complete {ι : Type} [Fintype ι] [DecidableEq ι] (R : Spectrum ι) :
    CompleteLayers (R := R) Device.Ripe

end SR
end OAI.NumberTheory.Langlands.BlochKato
