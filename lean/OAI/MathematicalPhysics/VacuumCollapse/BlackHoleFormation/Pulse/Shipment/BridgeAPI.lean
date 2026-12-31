module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Shipment.BridgeCross
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Route
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.ShellEdgeTankAPI

/-!
# Routing a shipment across the bridge

This is where we record that the constructed metric agrees with
the old one from a Hearth through the departure cut, and where
we use the identification of the AP datum with the news prescription.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Shipment

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open Physical AP

open SmoothBranching

class RouteAPI : Prop where
  build : ∃ D ∈ Backdrop.general, ∃ A₀ : ℝ, 2 ≤ A₀ ∧
    ∀ (s : Shipment), s.Good → A₀ ≤ s.A →
    ∀ (l : ℝ) (disk : Set (V 3)) (g : Param → V 4 → Mat 4 4) (d : Param → Backdrop),
    (∀ p ∈ Ioo l 1 ×ˢ disk, s.Tail D p (g p) (d p)) →
    ∀ (a : Hearth) (f : Param → News),
    a.R = s.R → a.b.v = s.t.a → (∀ n, rad n = 1 → a.b.edge n = s.e.edge n) →
    (∃ r > 0, ∀ p ∈ s.e.ribbon s.t.a r, a.f.a (event p) = gmat 1 (s.e.u p) p) →
    (∀ p ∈ Ioo l 1 ×ˢ disk, ∀ G, AtMinus s.t.a s.t.L (s.c p).S G → a.Reads G (f p)) →
    ∃ B, Route a d l disk f (s.t.patterns s.spin s.seed s.c) B ∧
      ∀ p ∈ Ioo l 1 ×ˢ disk, (B p).From (Handoff.back s.spin (g p))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Shipment
