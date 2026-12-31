module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Dye
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Weave

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Budget

open Studio ED Pad
open Cap hiding Cost

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
variable [MeasurableSpace K] [BorelSpace K]
variable {R : Type} [CommRing R] (B : Budget R (Cost (Pole K)))
variable (E : Point) [Module E.R R]
variable [B.toSpectrum.Resonates E] [B.FiniteLength E] (w : Widths)

def resin (d : ℕ →₀ Pole K) : ((B.cadre E w).piano d).Banks :=
  fun m _ r => {x | B.Bounded (d, 0) r (B.includeCadre E w (.of (ZMod m)) x.val)}

end OAI.NumberTheory.Langlands.BlochKato.TP.Budget
