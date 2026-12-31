module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas.GeoAtlasLocal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTBasic

/-! Local isometries. -/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

open Set Filter
open scoped Topology
set_option autoImplicit false

variable (S T : ST)

/-- Local version of `Iso` at `p ∈ S.pts`. -/
structure IsoAt (f : S → T) (p : S) : Prop where
  map : S.MapAt T.toAtlas 2 f p
  metric : S.pull T.toAtlas f T.g =ᶠ[𝓝[S.pts] p] S.g
  future : ∀ᶠ q in 𝓝[S.pts] p,
    ∀ v, S.Future q v → T.Future (f q) ((S.diff T.toAtlas f q).mv v)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST
