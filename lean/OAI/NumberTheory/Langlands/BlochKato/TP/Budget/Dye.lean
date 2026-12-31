module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Pigment.Hue
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Scalar
public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Cadre
public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Gauge

/-!
# Pigment by gauge
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Budget

open Studio ED Pad
open Cap hiding Cost

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
variable [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [CommRing R] (B : Budget R (Cost (Pole K)))
variable (E : Point) [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E] (w : Widths)

/-- Scalar label radius in the base box. -/
def ember (m : ℕ) [NeZero m] (r : ℝ) : Set ((B.cadre E w).scalar m) :=
  {x | B.Bounded 0 r (B.includeCadre E w (.of (ZMod m)) x.val)}

variable [Algebra K0 R] [Quartic] [Package]

/-- Pair cap radius. -/
def dye : (B.cadre E w).Pigment where
  low m _ d r := {x | B.Gauge (d, 0) r (B.includeCadre E w (Coef.pair m) x)}

end OAI.NumberTheory.Langlands.BlochKato.TP.Budget
