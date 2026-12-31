module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Sound
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Attic.Book
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Shines.Radiance

/-! Each shining Aura is sound. -/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio
namespace Aura

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {R : Rates K} {A : Aura K}

private theorem fits (h : A.Shines R) : A.Attic R where
  toStageLights := h.toStageLights
  rig := h.rig
  voyage := h.voyage
  ready := h.bright.ready
  panel_ok := A.panel_ok
  clear I := h.clear I.alloySize
  air I := h.air I.alloySize
  boarded I := h.boarded I.alloySize
  lit I := h.lit I.alloySize
  shade_use p _ I := h.raw_use I.alloySize (ounce_light p)

public theorem Shines.sound (h : A.Shines R) : A.Sound R :=
  ⟨h,(fits h).bindery h.era⟩

end Aura

public theorem ShineAPI.soundAPI (h : ShineAPI) : SoundAPI := by
  intro K _ _ _ _ _ _ _ _ _ _ R _ A st
  exact (h K R A st).sound

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
