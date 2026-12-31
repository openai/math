module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Coords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorGeoDefs

/-!
# Incoming light from the wall

Condition that every (nonzero, future-directed) null geodesic through
the indicated disk has a past endpoint on the wall, with marking in a
given window. Here we take physical geodesics; the endpoint refers to
the topology of the conformal spacetime.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section

open Filter Topology

/-- Incoming light through the central disk. -/
def Incoming (L : Universe) (μ : V 3 → L.M) (window : Set cyl) : Prop :=
  ∀ z ∈ World.disk, ∀ p : Tangent L.M, p.base = μ z → p.vec ≠ 0 →
    L.g.IsCausal p → L.g.normSq p = 0 →
      ∃ x ∈ L.face, L.mark x ∈ window ∧
        Tendsto (L.g.pos L.phys p) (lowerEnd (L.g.life L.phys p)) (𝓝 x)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
