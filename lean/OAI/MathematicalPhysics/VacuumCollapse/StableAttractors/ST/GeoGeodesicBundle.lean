module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.IsoAt
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasConstruct

/-!
# Shooting map definitions
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

set_option autoImplicit false

open Set Filter Topology

variable (S : ST)

/-- Geodesic flow on the tangent bundle. -/
def shot (z : S.tan) (t : ℝ) : S.tan :=
  ⟨S.shoot z.base z.vec t, S.shootVel z.base z.vec t⟩

/-- Segment in the interior. -/
structure Shot (p : S) (v : X 4) (t : ℝ) : Prop where
  time : t ∈ S.times p v
  interior : ∀ s ∈ uIcc 0 t, S.Interior (S.shoot p v s)

/-- Exponential with varying basepoint, as map into pairs. -/
def pairExp (z : S.tan) : S × S :=
  (z.base, S.exp z.base z.vec)

/-- Push a vector field along a path. -/
def pushAlong (T : ST) (f : S → T) (x : ℝ → S) (v : ℝ → X 4) (t : ℝ) : X 4 :=
  (S.diff T.toAtlas f (x t)).mv (v t)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST
