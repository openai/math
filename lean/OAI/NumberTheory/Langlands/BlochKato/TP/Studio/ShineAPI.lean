module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Shines

/-!
# Interface for world-scale stage illumination
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio


/-- Illumination package. -/
def ShineAPI : Prop :=
  ∀ (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    [ContactMarginal K] [PrimeDistribution K]
    (R : Rates K) [R.Valid] (A : Aura K), A.StageLights R → A.Shines R

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
