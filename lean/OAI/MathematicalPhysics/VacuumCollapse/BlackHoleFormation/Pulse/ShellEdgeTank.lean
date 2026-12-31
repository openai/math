module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.AP
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Edge.Slice
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Tank
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Coords

/-!
# Front and edge for the compact tank
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

set_option autoImplicit false
noncomputable section
open SmoothBranching

section
namespace Edge

open Filter Set
open scoped Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-- Slice in the handoff coordinates. -/
def slice (a : V 3) (track : ℝ → Front) : Slice :=
  ⟨track, fun p => Kerr.rot a (Handoff.twirl p.1) p.2⟩

end Edge
end

namespace Tank
open Filter Edge
open scoped Topology

variable (T : Tank)

def ham (c : Chest) : Ham := engine 1 (AP.Scri.lapse T.L) c.u

def track (f : Front) (c : Chest) : ℝ → Front :=
  (T.ham c).advance T.a f

def slice (a : V 3) (f : Front) (c : Chest) : Slice :=
  Edge.slice a (T.track f c)

/-- Single successful propagation. -/
abbrev Ride (Z : ℝ) (f : Front) (c : Chest) : Prop :=
  (T.ham c).Ride T.a f Z T.W

/-- Successful propagation of `f` for the family,
with control at handoff (slice using spin vector `a`). -/
def Rides (Z δ : ℝ) (a : V 3) (f : Front) (c : Param → Chest) : Prop :=
  ∀ᶠ p in 𝓝ˢ params,
    T.Ride Z f (c p) ∧ (T.slice a f (c p)).Good δ

end Tank

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse
