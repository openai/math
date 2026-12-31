module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Device
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Place
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# Requirements and meters to carry through stabilization

Primitive data of an east policy. Its compatibility conditions and
regularity requirements are specified separately.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

open SmoothBranching

structure Policy where
  /-- East invariant through stabilization (including east marks). -/
  Supports : Cal.Site → Prop
  /-- Representation on a device. -/
  Mount : Cal.Site → EastDevice → (Hb.Knob → ℝ) → Prop
  /-- Extra requirements that can be requested when picking a device,
  e.g., to apply the laser. -/
  Special : Cal.Site → EastDevice → (Hb.Knob → ℝ) → Prop
  deriving Inhabited

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
