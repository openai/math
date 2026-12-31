module

public import OAI.NumberTheory.Langlands.BlochKato.TP.RefineAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Launch.Ready
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Panels.Input

/-!
# Wall refinement in a ready launch with panels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Studio Pad ED Local

class RefineAPI [Division] [TorsionData] [Code.Phases] : Prop where
  refines
    {K d : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] [GalCompact K] [Stabilizers K] [HasContact K]
    [Fintype d]
    {R : Rates K} {χ : Chime K d} {w : Widths}
    {W : World (Chart.little K) w χ.weight} :
    Launch.Ready R χ w W →
    R.catalog.Panels (Chart.little K) w W.B W.E χ.weight W.m (R.mix χ) →
    Refines W

end OAI.NumberTheory.Langlands.BlochKato.TP
