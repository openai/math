module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelDark
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Deck.SecondKernelClearWedge -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.DarkTest

-- internal

/-!
# Darkness as a local test equation

For use in V J1. A weakly continuous test for darkness on the lobby arc
patches: the momentum Hessian must be proportional to that of the time
component of the covector (equivalently, `y` must be linear on the cone).

This criterion makes it easy to continue tests in weak topologies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false

public section
noncomputable section

open Kernel Veil Beat Weak Wedge Filter Topology

@[expose] section

abbrev PairIdx := Fin 3 × Fin 3

def vert (i : PairIdx) (y : Z → ℝ) := pd (.inr i.1) (pd (.inr i.2) y)

variable {c : Source.Config} (s : Station c)

/-- Proportionality minor of two vertical Hessians. -/
def listen (i j : PairIdx) (y : Z → ℝ) : Z → ℝ :=
  let q₀ := fun z : Z => z.q s.glass 0
  vert i q₀ * vert j y - vert j q₀ * vert i y

/-- To test darkness of either input, test for vanishing of all
`listen` minors on its ray transform. -/
structure RayTests (R : ℝ) (D : Drum) : Prop where
  incoming_linear {z} : ForwardSky s R z →
    IsLinearMap ℝ (fun b => s.incoming (s.unstableField b) z)
  backward_linear [Tick] {z} : Away s (interior D.wedge) z →
    IsLinearMap ℝ (fun a => (s.backward a).y z)
  forward (b) : b ∈ s.inDark R ↔
    ∀ z, ForwardSky s R z → Cyl.rad z.1 < R → ∀ i j, WEq (s.listen i j (s.forward b).y) 0 z
  backward (a) : a ∈ s.outDark R ↔
    ∀ z, Away s (interior D.wedge) z → Cyl.rad z.1 < R →
      ∀ i j, WEq (s.listen i j (s.backward a).y) 0 z

end

variable {c : Source.Config} [c.Ready] {s : Station c} {R : ℝ} {D : Drum}

theorem Deck.rayTests (h : s.Deck D) (hl : s.Lobby R) : s.RayTests R D := /-impl-/
  open DarkTransform DarkTest in {
    incoming_linear := incoming_linear h.good hl
    backward_linear hz :=
      backward_linear h.good hl (Away.subset hz h.clear_wedge)
    forward := in_iff h.good hl
    backward := out_iff h.good hl (covers_deck h) h.clear_wedge
  }

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station
