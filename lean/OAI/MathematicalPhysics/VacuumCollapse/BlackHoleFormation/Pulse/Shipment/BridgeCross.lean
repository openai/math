module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Shipment.BridgeShipment
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry.BridgeNook
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AtMinus
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ferry.BridgeFoot
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Far
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Backdrop
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.PhysicalFinale

/-!
# From AP and backdrop to an available Ferry

Conclusion of the bridge construction (before connecting to a Hearth and
the news reading). First the good-backdrop and large-scale tolerances are
fixed. Then we can handle any prepared shipment (a family of compact AP
experiments) and selection of continuations. We retain smooth dependence
on parameters along the relevant generator segments, and a uniform
curvature bound.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Shipment

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open AP Handoff

open SmoothBranching

variable (s : Shipment)

/-- Individual continuation choices required. -/
structure Tail (D : Set Backdrop) (p : Param) (g : V 4 → Mat 4 4) (d : Backdrop) : Prop where
  param : p ∈ params
  far : ∃ k, 40 ≤ k ∧ Far k s.A 0.02 s.spin g
  compact : Matches s.A 0.02 s.spin g (s.c p)
  backdrop : d ∈ D
  slab : ∀ z ∈ Kerr.Cylinder, z 0 < 0.001 → d.g z = g z

structure Delivery (p : Param) (d : Backdrop) (b : Ferry) : Prop where
  available : b.Available
  length : b.R = s.R
  v0 : b.v0 = s.t.a
  height : ∀ n, rad n = 1 → b.height b.v0 n = s.e.edge n
  seam : ∀ z ∈ b.bottom, ∀ᶠ q in 𝓝 z, 0 ≤ Kerr.x q → b.hP.mat q = cg 1 s.e.u q
  reads : AtMinus s.t.a s.t.L (s.c p).S b.hP.mat
  edge : b.f = (s.slice p).edge
  addr : b.addr = (s.slice p).address
  finale : Physical.Finale s.R d.cyl.g b.hF

class API : Prop where
  cross : ∃ D ∈ Backdrop.general, ∃ A₀ : ℝ, 2 ≤ A₀ ∧
    ∀ (s : Shipment), s.Good → A₀ ≤ s.A →
    ∀ (U : Set Param) (g : Param → V 4 → Mat 4 4) (d : Param → Backdrop),
    (∀ p ∈ U, s.Tail D p (g p) (d p)) →
    ∃ B : Param → Ferry, (∀ p ∈ U, s.Delivery p (d p) (B p)) ∧
      (∀ p ∈ U, (B p).From (back s.spin (g p))) ∧
      ∀ y, Ferry.Series {x | (x, y) ∈ U} (fun x => B (x, y))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Shipment
