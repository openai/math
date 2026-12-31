module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Launch.Orbiter
public import OAI.NumberTheory.Langlands.BlochKato.TP.Harbor
public import OAI.NumberTheory.Langlands.ArtinContact
public import OAI.NumberTheory.Langlands.ContactMarginal
public import OAI.NumberTheory.Langlands.Prime
public import OAI.NumberTheory.Langlands.MotionProjection

/-!
# From Harbor to Orbiter
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Launch

open ED Studio

class LaunchAPI [Division] [TorsionData] : Prop where
  launch {K d : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] [GalCompact K] [Stabilizers K] [HasContact K]
    [StabProjection K] [ArtinContact K] [ContactMarginal K] [PrimeDistribution K]
    [Fintype d] (R : Rates K) [R.Valid] (χ : Chime K d) :
    χ.Sound → χ.Spare →
    (∃ P : Packets K, P.Feasible R ∧ P.Fast ∧ P.Compensates) →
    Harbor R χ → Orbiter R χ

end OAI.NumberTheory.Langlands.BlochKato.TP.Launch
