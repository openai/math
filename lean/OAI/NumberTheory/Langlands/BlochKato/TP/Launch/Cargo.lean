module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Launch.Skein
public import OAI.NumberTheory.Langlands.BlochKato.TP.Launch.Payload

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Launch

open Studio Pad ED ED.Code Cap

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    {α : Type} [Fintype α]

/-- Criterion to take an extra on board: it's enough to produce it in each
concrete World after upgrades. -/
def Cargo [Division] [TorsionData] [Phases] (R : Rates K) (χ : Chime K α)
    (X : Extra K) : Prop :=
  ∀ [Quartic] [QuarticLaws] [Package] w W B,
    Skein R χ w W B → X _ _ B

end OAI.NumberTheory.Langlands.BlochKato.TP.Launch
