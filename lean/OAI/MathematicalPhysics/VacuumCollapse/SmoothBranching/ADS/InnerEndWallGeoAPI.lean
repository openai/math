module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorGeoDefs

/-!
# Physical geodesics at the wall

If a nonconstant physical causal geodesic ends at the wall, it must be null,
and have infinite affine length to that end (`upper` and `lower`).
These statements concern endpoints in the topology of the conformal extension.
No field equations or gauge assumptions are needed.

See ADm1.2. We use the timelike multiplier argument for both cases.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

public section

open Set Filter Topology
open scoped ContDiff

class WallGeoAPI : Prop where
  upper {M : Mfd 4} {W : Wall M} {k : ℕ∞ω} {D U : Set M} {p : Tangent M} {x : M}
    (hd : W.Dirichlet k D) (pn : p.vec ≠ 0) (pc : W.g.normSq p ≤ 0)
    (hp : p.base ∈ U) (hu : IsOpen U) (hs : U ⊆ interior D) (hx : x ∈ W.face D)
    (lim : Tendsto (W.g.pos U p) (upperEnd (W.g.life U p)) (𝓝 x)) :
    W.g.normSq p = 0 ∧ Ici 0 ⊆ W.g.life U p
  lower {M : Mfd 4} {W : Wall M} {k : ℕ∞ω} {D U : Set M} {p : Tangent M} {x : M}
    (hd : W.Dirichlet k D) (pn : p.vec ≠ 0) (pc : W.g.normSq p ≤ 0)
    (hp : p.base ∈ U) (hu : IsOpen U) (hs : U ⊆ interior D) (hx : x ∈ W.face D)
    (lim : Tendsto (W.g.pos U p) (lowerEnd (W.g.life U p)) (𝓝 x)) :
    W.g.normSq p = 0 ∧ Iic 0 ⊆ W.g.life U p

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
