module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Tank.API
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ShellEdgeTank

/-!
# Pulse family for the bridge construction

Here we bundle up the compact AP ingredients for one family and specify
their requirements. This does not include the handoff and post-handoff
spacetimes; choices of those will be made individually.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching
open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open AP Edge

structure Shipment where
  e : Embark
  t : Tank
  spin : V 3
  A : ℝ
  tol : ℝ
  c : Param → Chest
  R : ℝ

namespace Shipment

variable (s : Shipment)

def Z := 7 * s.A

def seed := Front.seed s.e.edge

def slice (p : Param) := s.t.slice s.spin s.seed (s.c p)

structure Good : Prop where
  size : 2 ≤ s.A
  length : 0 < s.R
  embarks : ∃ r, s.e.Good 40 s.t.a r ∧ s.t.Dock s.e r s.c
  runs : s.t.Runs 40 s.Z s.e.inlet s.c
  coat : ∀ p ∈ params, s.t.Coat s.Z (s.c p)
  tolerance : s.tol ≤ 0.0000001
  rides : s.t.Rides s.Z s.tol s.spin s.seed s.c

end Shipment

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse
