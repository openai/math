module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Velocity
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEDefs

/-!
# Periodic slots

Definitions for [V] F1, F3 and G; see `CanonicalAPI` and `Stability`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cyl ER

variable {c : Config}

/-- Periodic data on a medium tube (comfortably containing the marked
orbit). Also periodic on extensions. -/
structure Medium (k : ℕ∞) (f : Frozen) (g : TenF) (L : ℝ) : Prop where
  pos : 0 < L
  periodic : Periodic g L
  data_periodic : Periodic f.data L
  temporal : ∀ x ∈ tube 0.35, Temporal (tensor g x)
  reg : COn k g (tube 0.35)
  data_reg : COn k f.data (tube 0.35)

/-- Periodic frame solution without pins imposed. -/
structure FrameOrbit (g : TenF) (v : Rates) (L : ℝ) (z : ℝ → Frame c) : Prop where
  periodic : Function.Periodic z L
  valid : ∀ t, (z t).Valid
  deriv : ∀ t, HasDerivAt z (frameVel (tensor g) v t (z t)) t

/-- Voice coefficient through time. -/
def voiceA (f : Frozen) (g : TenF) (v : Rates) (z : ℝ → Frame c) (t : ℝ) :
    Voices c →L[ℝ] Voices c :=
  voiceLin f g v t (z t)

/-- Stability of the voice block. -/
structure VoiceStable (f : Frozen) (g : TenF) (v : Rates) (z : ℝ → Frame c) : Prop where
  cont : Continuous (voiceA f g v z)
  decay : ∃ δ > 0, ∃ C : ℝ, ∀ s t : ℝ, s ≤ t →
    ‖Ode.prop (voiceA f g v z) s t‖ ≤ C * Real.exp (-δ * (t-s))

/-- Hypotheses for the periodic slots solution. -/
structure CanonBase (c : Config) (f : Frozen) (g : TenF) (L : ℝ) (m : Mark) : Prop where
  medium : Medium (c.arity + 3) f g L
  mark : IsMark (tensor g) L m
  good : Good c m.v
  stable : VoiceStable f g m.v (canonical c (tensor g) L m)

/-- Full normalized periodic slots. -/
structure NormalSlots (f : Frozen) (g : TenF) (L : ℝ) (m : Mark) (s : ℝ → Slots c) : Prop where
  frame : Normal (tensor g) L m (fun t => (s t).1)
  periodic : Function.Periodic s L
  deriv : ∀ t, HasDerivAt s (velocity f g m.v t (s t)) t

def canonicalSlots (c : Config) (f : Frozen) (g : TenF) (L : ℝ) (m : Mark) :
    ℝ → Slots c :=
  Classical.epsilon (NormalSlots f g L m)

/-- Full variation, including rates. -/
structure SlotResponse (f : Frozen) (g : TenF) (v : Rates) (L : ℝ) (s : ℝ → Slots c)
    (dg : TenF) (dv : Rates) (ds : ℝ → Slots c) : Prop where
  periodic : Function.Periodic ds L
  deriv : ∀ t, HasDerivAt ds (linVelocity f g dg v dv t (s t) (ds t)) t
  pin : (ds 0).1.pin = 0

/-- Variation of `canonicalSlots`. -/
def dSlots (c : Config) (f : Frozen) (g : TenF) (L : ℝ) (m : Mark) (dg : TenF) :
    ℝ → Slots c :=
  Classical.epsilon (fun ds =>
    ∃ dv, SlotResponse f g m.v L (canonicalSlots c f g L m) dg dv ds)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
