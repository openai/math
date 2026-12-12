module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensor.Defs
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.MaskPrice.Read

/-! # The read of a sensor -/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors

open OAI.NumberTheory.Transcendence.Tensor (Plane)

lemma Has.read {R L : Type} [CommRing R]
    {S : Sensors R L} {z : L → R} {t : Tent}
    (V : View Plane L) (h : S.Has z t) :
    (S.bose V).Read (Signal.C z) t.mask.profile := by
  obtain ⟨i, rfl, rfl⟩ := h
  exact V.read_maskBose S.masks S.z i

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors
