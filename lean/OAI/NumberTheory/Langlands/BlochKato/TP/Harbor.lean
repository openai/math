module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Scroll
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Panels.Input
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Chart.Little
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Ink
public import OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCatalog
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mix

/-! # TP Harbor: world promise after spectral extension -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.BlochKato.TP

open ED Pad

variable [Division] [TorsionData] {K d : Type}
  [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [GalCompact K] [Stabilizers K] [HasContact K]
  [Fintype d]

def Harbor (R : Rates K) (χ : Chime K d) : Prop :=
  ∀ w : Widths, ∃ W : World (Chart.little K) w χ.weight,
    Local.Billed W.B W.E (Pole.pin K) ∧
      R.catalog.Panels (Chart.little K) w W.B W.E χ.weight W.m (R.mix χ)

end OAI.NumberTheory.Langlands.BlochKato.TP
