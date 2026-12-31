module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.Shape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Workspace.Sign
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalSkyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.Panels
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManNullDefs

/-!
# The closed-face continuation carries a null cylinder

Interface for the global construction (Theorem A; see Am1, Am2).
`SolvedA` describes the situation with passage repaired and exterior
assembled; `preA` and `hzA` are given by signs in two regions, not yet
identified here in causal terms. We show the second of these is exactly
a regular null cylinder extending from the passage out to null infinity,
and the physical frontier is just the physical cylinder.
The cylinder is constructed by joining two pieces. Its regularity,
including at the seam, can be higher than that of the upper parametrization
in the input; in particular it is smooth in the physical part off a single
generator.

For use in the reflecting problem we also consider `ShapeA`, requiring
less about completion geometry. The cylinder itself needs no assumptions
about structure at null infinity. When used at an actual timelike wall,
we will have some additional metric and strip properties at the wall,
and we establish corresponding regularity of the embedding through
the wall.

Also included here are consequences such as causal paths out to the cut.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World

set_option autoImplicit false

public section

open Set Filter Topology
open scoped ContDiff

namespace Workspace

/-- Additional regularity of the strip running through its final cut.

Causality of the longitudinal direction and monotonicity of the
optical function hold locally through the cut. The strip already
supplies coordinate identities locally, but the regularity of the
clock here is stronger (high regularity, even smooth through the cut
at points where `Ω` is smooth).
-/
structure Through (w : Workspace) (r : ℕ) (Ω : w.N → ℝ)
    (s : Strip w.N) : Prop where
  causal : ∀ θ, ∀ᶠ p in 𝓝 (0, 1, θ), w.h.causal (s.F p) (s.vel p)
  test : ∀ θ, ∀ᶠ x in 𝓝 (s.F (0, 1, θ)), w.h.WTimeAt s.u x
  regular_T : ∀ θ, CdAt w.N line r s.T (s.F (0, 1, θ))
  smooth_T : ∀ θ, (∀ᶠ x in 𝓝 (s.F (0, 1, θ)), CdAt w.N line ∞ Ω x) →
    ∀ᶠ x in 𝓝 (s.F (0, 1, θ)), CdAt w.N line ∞ s.T x

structure ShapeCylinderFacts (w : Workspace) (r : ℕ) (G : Graph.Horizon) (F : Sky w.N)
    (s : Strip w.N) : Prop where
  null : (w.cylinder G s).IsNull w.h r
  end_strip : (w.cylinder G s).NullEnd F.Ω w.D (range (fun θ => s.F (0, 1, θ)))
  complete : (w.cylinder G s).complete = w.hzA G s
  image : (w.cylinder G s).image = w.P ∩ w.hzA G s
  good : (w.cylinder G s).good ⊆ w.P ∩ w.hzA G s
  frontier_eq : w.P ∩ frontier (w.preA G s ∩ w.P) = w.P ∩ w.hzA G s
  smooth : ∀ x ∈ (w.cylinder G s).good, w.Smooth x
  panels : w.g.Panels (w.preA G s ∩ w.P) (w.cylinder G s).good
  almost : w.N.Null 3 ((w.P ∩ w.hzA G s) \ (w.cylinder G s).good)
  ancestor : ∀ p ∈ w.P ∩ w.hzA G s, ∀ᶠ t in atBot,
    ∃ z ∈ annulus, G.gap (tx t z) = 0 ∧ w.g.Causal w.P (w.ec.symm (tx t z)) p
  end_regular (through : w.Through r F.Ω s) (θ : sph 2)
      (hr : ∃ U, s.F (0, 1, θ) ∈ U ∧ w.h.Regular ((r : ℕ∞ω) + 1) U) :
    CdAt (line ×ᵐ sph 2) w.N r (w.cylinder G s).e (1, θ)
  end_smooth (through : w.Through r F.Ω s) (θ : sph 2) (hθ : θ ≠ (w.cylinder G s).star)
      (hr : ∃ U, s.F (0, 1, θ) ∈ U ∧ w.h.Regular ∞ U)
      (hΩ : ∀ᶠ x in 𝓝 (s.F (0, 1, θ)), CdAt w.N line ∞ F.Ω x) :
    ∀ᶠ p in 𝓝 (1, θ), CdAt (line ×ᵐ sph 2) w.N ∞ (w.cylinder G s).e p

structure CylinderFacts (w : Workspace) (r : ℕ) (G : Graph.Horizon) (F : Sky w.N)
    (s : Strip w.N) : Prop extends w.ShapeCylinderFacts r G F s where
  ending : (w.cylinder G s).NullEnd F.Ω w.D (range (fun θ => F.e (0, θ)))
  closed : F.Closed w.g w.h (w.preA G s ∩ w.P) (w.preA G s) w.P w.D

end Workspace

class CylinderAPI : Prop where
  cyl {w : Workspace} {r : ℕ} {d : Data} {gi ge rp : V 4 → Mat 4 4}
    {G : Graph.Horizon} {F : Sky w.N} {s : Strip w.N} :
    w.SolvedA r d gi ge rp G F s → w.CylinderFacts r G F s
  cyl_shape {w : Workspace} {r : ℕ} {gi ge rp : V 4 → Mat 4 4}
    {G : Graph.Horizon} {F : Sky w.N} {s : Strip w.N} :
    w.ShapeA r gi ge rp G F s → w.ShapeCylinderFacts r G F s

namespace Workspace.ShapeA
export CylinderAPI (cyl_shape)
end Workspace.ShapeA

namespace Workspace.SolvedA
export CylinderAPI (cyl)
end Workspace.SolvedA

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World
