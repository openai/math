module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Launch.Craft
public import OAI.NumberTheory.Langlands.BlochKato.TP.Harbor

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Launch

open Studio ED

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    {α : Type} [Fintype α]

variable (K) in
abbrev Extra := ∀ (D : Cadre K) (p : D.Pigment), Braid D p → Prop

def Payload [Division] [TorsionData] (R : Rates K) (χ : Chime K α) (X : Extra K) : Prop :=
  χ.Sound → χ.Spare →
  (∃ P : Packets K, P.Feasible R ∧ P.Fast ∧ P.Compensates) →
  Harbor R χ → ∃ C : Craft R χ, X C.D C.dye C.B

end OAI.NumberTheory.Langlands.BlochKato.TP.Launch
