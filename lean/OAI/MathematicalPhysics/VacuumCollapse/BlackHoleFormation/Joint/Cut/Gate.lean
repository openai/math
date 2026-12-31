module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.CausalSkyFarGlue

/-!
# Conditions at the entry gate of a far tile
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Gate

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching

open Set Filter Topology

/-- The painted entry set, in `sp` coordinates, should be compact and cover the whole
gate for t near T. -/
structure Valid (G T : ℝ) (K : Set (V 3)) : Prop where
  mem : MapsTo (tx G) K (Far.core G T)
  compact : IsCompact K
  late : ∃ t < T, ∀ z, tx G z ∈ Far.core G T → t ≤ Far.t (tx G z) → z ∈ K

/-- Two sides of convergence. We need the second (`lower`) only below the top. -/
structure Converges {ι : Type} (G T : ℝ) (l : Filter ι) (K' : ι → Set (V 3))
    (K : Set (V 3)) : Prop where
  upper : ∀ U, IsOpen U → K ⊆ U → ∀ᶠ i in l, K' i ⊆ U
  lower : ∀ z ∈ K, Far.t (tx G z) < T → ∀ U ∈ 𝓝 z, ∀ᶠ i in l, (K' i ∩ U).Nonempty

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Joint.Cut.Gate
