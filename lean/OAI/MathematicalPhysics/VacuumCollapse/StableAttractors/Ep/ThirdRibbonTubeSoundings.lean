module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeSoundingsDefs

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck.ThirdRibbonTubeDelivery

-- internal

/-!
# Soundings API

The additional properties, from the delivery lemmas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section

theorem soundings : Usually Soundings := /-impl-/ by
  apply Deck.via_salon
  intro _ _ _ h n D l A σ hb
  have e := h.etch hb
  refine ⟨e.product, e.toRide, ?_, fun hu => e.cash hu, fun ht hw => e.clocked ht hw⟩
  intro x y hx hy _ ht
  simp only [Deck.draw_eq]
  intro hf
  exact (e.look hy).secant (e.look hx) e.noLoop ht hf.symm

theorem sound_sheet : Usually SoundSheet := /-impl-/ by
  apply Deck.via_salon
  intro _ _ _ h n D l A σ hb
  have e := h.etch hb
  simp only [Deck.draw_eq]
  constructor
  · intro x hx ht
    exact (e.early hx ht).deep_position
  · intro u t hx ht
    exact (e.early hx ht).deep_normal (e.master hx)

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
