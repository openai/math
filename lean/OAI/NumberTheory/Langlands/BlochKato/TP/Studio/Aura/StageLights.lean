module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Pigment.HueSwatch
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fixture

/-!
# World-scale input
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

namespace Aura

structure StageLights (A : Aura K) (R : Rates K) : Prop where
  fixture : A.L.Fixture R
  ok : A.dye.OK

end Aura

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
