module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.AssemblyAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Pigment.Sculpt

/-!
# Sharpened Y face theorem
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open ED Pad ED.Code
open Cap hiding Cost

def SculptAPI : Prop :=
  ∀ [Division] [TorsionData] [Phases] [Quartic] [Package]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    [ContactMarginal K] [PrimeDistribution K]
    (R : Rates K) [R.Valid]
    {d : Type} [Fintype d] (χ : Chime K d) (w : Widths)
    (W : World (Chart.little K) w χ.weight),
    Launch.Ready R χ w W →
    (W.B.dye W.E w).Sculpt R

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
