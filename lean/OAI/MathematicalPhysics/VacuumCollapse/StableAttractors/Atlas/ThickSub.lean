module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasBasic

/-! Domain condition for restricting atlases; API in `Sub`. -/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas

open Set Filter
open scoped Topology
set_option autoImplicit false

/-- A thick restriction of the manifold: the restricted domain
`M.pts ∩ s` is contained in the closure of its relative interior
in `M.pts`. -/
def ThickSub {d : ℕ} (M : Atlas d) (s : Set M) : Prop :=
  M.pts ∩ s ⊆ closure {p ∈ M.pts | s ∈ 𝓝[M.pts] p}

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas
