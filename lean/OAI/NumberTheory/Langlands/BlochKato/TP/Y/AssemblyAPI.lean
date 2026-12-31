module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Launch.Ready
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Assembly
public import OAI.NumberTheory.Langlands.BlochKato.TP.Valid
public import OAI.NumberTheory.Langlands.Prime
public import OAI.NumberTheory.Langlands.ContactMarginal

/-!
# The Y market theorem
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open ED Pad ED.Code
open Cap hiding Cost

def AssemblyAPI : Prop :=
  ∀ [Division] [TorsionData] [Phases] [Quartic] [Package]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
    [ContactMarginal K] [PrimeDistribution K]
    (R : Rates K) [R.Valid]
    {d : Type} [Fintype d] (χ : Chime K d) (w : Widths)
    (W : World (Chart.little K) w χ.weight),
    Launch.Ready R χ w W →
    (∃ C, ∀ (M : ℕ) [NeZero M], CatalystInput (Chart.little K) w W.B W.E M C) →
    Assembly R χ w W

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
