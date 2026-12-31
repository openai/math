module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Bindery
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.ShineAPI

/-! Illumination with the dock and transport. -/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

structure Aura.Sound (A : Aura K) (R : Rates K) : Prop extends A.Shines R, A.Bindery

/-- Package parallel to ShineAPI, including the IPC constructions. -/
def SoundAPI : Prop :=
  ∀ (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    [ContactMarginal K] [PrimeDistribution K]
    (R : Rates K) [R.Valid] (A : Aura K), A.StageLights R → A.Sound R

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
