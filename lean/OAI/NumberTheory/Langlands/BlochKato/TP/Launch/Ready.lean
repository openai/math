module

public import OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCatalog
public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Cadre
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Chart.Little
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.CadreRect
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rendered
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Triangle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Scroll
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mix
public import OAI.NumberTheory.Langlands.BlochKato.TP.Slot.Show
public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Gallery
public import OAI.NumberTheory.Langlands.BlochKato.TP.Light.Pad
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Pens

/-!
# Ready for launch

Fronts, rays, pulse light, square geometry. This is common input for Y.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Launch

open Studio Pad ED Local

variable {K d : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [GalCompact K] [Stabilizers K] [HasContact K]
  [Fintype d]

open ED.Code

structure Ready [Division] [TorsionData] [Phases] (R : Rates K) (χ : Chime K d) (w : Widths)
    (W : World (Chart.little K) w χ.weight) : Prop where
  sound : χ.Sound
  spare : χ.Spare
  rendered : Rendered w.b
  small : ∀ i, w.b i ≤ 1
  aperture : w.l = Local.aperture
  triangular : R.catalog.Triangular
  gallery : R.catalog.Gallery (Chart.little K) w W.B W.E
  slot : Slot.Show (Chart.little K) w R.catalog (R.mix χ) W.B W.E χ.weight W.m
  rect (U : Coef) : ((W.B.cadre W.E w).rect U).OK R.catalog.pulse
  lit (G : Type) [AddCommGroup G] [Finite G] {x y} :
    x ≠ y → (Light.pad R (.standard (Chart.little K) w (Real.log (Nat.card G)))
      (W.B.slot W.E G) x y).Lit R
  lit_ray {I : Band} (h : I.Pos) (Y : Cost (Pole K) → Submodule W.E.R W.R)
      (hY : ∀ d, (Y d).toAddSubgroup = W.B.ray I d) {x y} :
    x ≠ y → (Light.pad (E := W.E) R (.standard (Chart.little K) w (I.mass 0)) Y x y).Lit R

end OAI.NumberTheory.Langlands.BlochKato.TP.Launch
