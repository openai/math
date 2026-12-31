module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The diamond invariant

We phrase the growth exponent from the chapter “Curvature in causal diamonds”
directly in terms of power bounds. In particular, the invariant makes no
reference to the Cauchy data, the model, or a choice of emitter.

To compare definitions, in a globally hyperbolic spacetime the maximum of
`|K|` exists on any nonempty causal diamond. One gets the same upper-bound
test by restricting to lower vertices strictly chronologically before the
ray: any vertex with a nonempty diamond can be covered using a slightly
earlier vertex. For such a fixed lower vertex the diamonds are eventually
nonempty and the infimum power for a big-O bound, as a nonnegative extended
real, is the limsup of log(1+maximum)/log(1/ρ). Indeed a power bound bounds
the limsup, since any multiplicative constant contributes zero in the limit;
conversely every strictly larger exponent works by exponentiation. Here ρ
is the remaining affine parameter. Thus testing all vertices gives the
supremum exponent over those vertices. We infimize also over rays, as in
the chapter; in our results the infimum is finite. We need only ray tails
and use all affine parametrizations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

variable (S : ST)

/-- A null geodesic of finite future affine length, seeing unbounded
curvature along the curve itself (so no future endpoint). -/
structure SingularRay (a b : ℝ) (x : ℝ → S) (v : ℝ → X 4) : Prop where
  order : a < b
  geodesic : S.Geodesic x v (Ioo a b)
  lightlike : ∀ t ∈ Ioo a b, S.Lightlike (x t) (v t)
  curvature : ∀ R : ℝ, ∃ᶠ t in 𝓝[<] b, R < |S.kretsch (x t)|

/-- Growth test using all fixed lower vertices. -/
def DiamondBound (b : ℝ) (x : ℝ → S) (d : ℝ) : Prop :=
  ∀ p ∈ S.pts, ∃ C : ℝ, ∀ᶠ t in 𝓝[<] b, ∀ z ∈ S.pts,
    S.Le p z → S.Le z (x t) → |S.kretsch z| ≤ C * (b - t) ^ (-d)

def diamondPowers : Set ℝ :=
  {d | 0 ≤ d ∧ ∃ a b x v, S.SingularRay a b x v ∧ S.DiamondBound b x d}

/-- Diamond growth invariant, with the real infimum convention.
In Theorem B `diamondPowers` is nonempty. -/
def W : ℝ := sInf S.diamondPowers

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST
