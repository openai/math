module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Euchre
public import OAI.NumberTheory.Langlands.BlochKato.TP.Launch.Orbiter
public import OAI.NumberTheory.Langlands.ArtinContact
public import OAI.NumberTheory.Langlands.ContactMarginal
public import OAI.NumberTheory.Langlands.Prime
public import OAI.NumberTheory.Langlands.MotionProjection

/-!
# Crown API

A compatible test outcome, given direct wind and launch data.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Crown

def Coronation : Prop :=
  ∀ {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    [StabProjection K] [ArtinContact K] [ContactMarginal K] [PrimeDistribution K]
    (R : Rates K) [R.Valid]
    {p : ℕ} [Fact p.Prime]
    {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
    [DecidableEq d] [Nonempty Δ] [Nonempty ι] (c : Cargo K p Δ ι d),
    c.Legal.{0} → c.HasWind → Launch.Orbiter R c.χ → c.Wins.{0}

end OAI.NumberTheory.Langlands.BlochKato.TP.Crown
