module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT.Wrap
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Barrier.Local
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Barrier.Propagate
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Barrier.Glow
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT.BarrierKerr
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Barrier.Seed
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT.Bridge.OK.Ferry
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT.Bridge.OK.Loft
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT.Shaft

/-!
# Through to the shaft

Proof registry for JT (absence of weak trapping).
Here we put together the three stages of the bridge obstruction.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT

set_option autoImplicit false

open SmoothBranching

theorem provider
    [Lor.PathTheory] [Lor.PushAPI] [Pulse.Old.AddressAPI]
    [Barrier.LocalAPI] [Barrier.GlowAPI] [KerrAPI] :
    BridgeAPI where
  blocked z h := by
    have f := h.ferry_sound
    have l := h.loft_sound
    have s := h.shaft_sound
    have v := h.valid
    have lit := KerrAPI.lit h.near
    obtain ⟨fs, ls, ss⟩ := h.safety lit f l s
    have fh := h.ferry_launch.head f fs (h.ferry_ride lit fs)
    have lr := l.roll v ls h.loft_link l.unit fh
    have lh := h.loft_launch.head l ls lr
    have sr := s.roll v ss h.shaft_link s.unit lh
    exact h.deep s ss sr

scoped[OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Main] attribute [instance] BlackHoleFormation.Physical.JT.provider

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.JT
