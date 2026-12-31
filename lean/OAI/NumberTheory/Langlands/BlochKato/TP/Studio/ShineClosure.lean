module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.ShineAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.InternalClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envelope.SilverClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Closure

/-!
# Illumination: closure
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio


theorem shineAPI : ShineAPI := by
  intro K _ _ _ _ _ _ _ _ _ _ R _ A h
  have k := Pixel.kit R
  exact @Aura.StageLights.shines epochIndex epoch K _ _ _ _ _ _ _ _ _ _ stageDefault _ _ A h
    rigging Envelope.silver k.era k.voyage

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
