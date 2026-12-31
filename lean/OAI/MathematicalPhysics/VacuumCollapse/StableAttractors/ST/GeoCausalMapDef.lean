module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.IsoAt

/-!
# Nonsingular causal maps
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

variable (S T : ST)

/-- A nonsingular future cone preserving map at a point.
Preservation is only required at the point itself. -/
structure ConeMapAt (f : S → T) (p : S) : Prop where
  map : S.MapAt T.toAtlas 1 f p
  det : (S.diff T.toAtlas f p).det ≠ 0
  future : ∀ ⦃v⦄, S.Future p v → T.Future (f p) ((S.diff T.toAtlas f p).mv v)

/-- A nonsingular map carrying future cone to future cone, at a point. -/
structure ConeIsoAt (f : S → T) (p : S) : Prop extends S.ConeMapAt T f p where
  of_future : ∀ ⦃v⦄, T.Future (f p) ((S.diff T.toAtlas f p).mv v) → S.Future p v

/-- An embedding carrying future cones to future cones. -/
structure ConeEmb (f : S → T) : Prop where
  emb : S.Embedding T.toAtlas 1 f
  cone : ∀ p ∈ S.pts, S.ConeIsoAt T f p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST
