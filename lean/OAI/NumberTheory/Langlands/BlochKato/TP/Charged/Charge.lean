module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Sailing
public import OAI.NumberTheory.Langlands.BlochKato.TP.Plays
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Swivel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.StageLights
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Pigment.Face
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Taxed

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {D : Cadre K} {dye : D.Pigment}

/-- Fleet/fuel hypotheses on site, level, and set of places. -/
structure Charged (R : Rates K) (W : D.Swivel dye) (ℓ : LieQuotient K)
    (S : Finset (Place ℚ)) : Prop where
  fixture : W.L.Fixture R
  ok : dye.OK
  face : dye.Face R
  taxed : Pixel.Taxed ℓ S

namespace Charged

variable {R : Rates K} {W : D.Swivel dye} {ℓ : LieQuotient K} {S : Finset (Place ℚ)}
  (h : Charged R W ℓ S)
include h

theorem equipped : D.Equipped R := h.fixture.equipped

theorem inf_mem : Place.infinite default ∈ S := by
  by_contra hi
  obtain ⟨_, h, _⟩ := h.taxed _ hi
  cases h

end Charged

end OAI.NumberTheory.Langlands.BlochKato.TP
