module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Middle.Base

/-!
# Coloring criterion at the gate

The cut matters in §21 not simply as obstruction to horizon smoothness, but
as source of an arc (and large total area). We arrange two batches of
reference signals at the gate, each supplying a winner at the very earliest
retarded label. This interface will let us transport colors further: a gate
point participating in an extremal path onward to Scri should have a unique
color. Indeed two colors at the same gate point would let us displace the
gate point to advantage ('cut the corner').
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Twin

set_option autoImplicit false
noncomputable section

open SmoothBranching

open Filter Set SmoothBranching.Middle
open scoped Topology

/-- A closed splitting (overlap allowed) of reachable gate points in Far
spatial coordinates. The directional condition says an overlap precludes
even first-order support of this set on one side of a hypersurface. It is
required only off the artificial side. -/
public structure Bicolor (last : ℝ) (K : Set (V 3)) (C : Bool → Set (V 3)) : Prop where
  compact : ∀ i, IsCompact (C i)
  cover : K = ⋃ i, C i
  tie : ∃ d < last, (∀ z ∈ K, d ≤ L z) ∧ (∀ i, ∃ z ∈ C i, L z = d)
  both {z} : z ∈ C false → z ∈ C true → L z < last →
    ∀ ℓ : V 3 →L[ℝ] ℝ, ℓ ≠ 0 → ∃ v, 0 < ℓ v ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), z + t • v ∈ K

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Twin
