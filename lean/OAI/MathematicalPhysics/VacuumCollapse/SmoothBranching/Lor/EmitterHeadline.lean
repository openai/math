module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorGeoDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterCurvatureDefs

/-!
# Singularity diagnostics for the principal theorems
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false
@[expose] public section

/-!
## Normal Jacobi volumes

For Theorem A(2) we phrase the volume test as follows.

* Jacobi fields are defined variationally: take the derivative of the position
  of a geodesic variation in its variation parameter, at variation parameter
  zero. There is no constraint on the velocities of varied geodesics. The
  domain of the variation need only be an open neighborhood of `{0} × interval`;
  e.g., its width can shrink arbitrarily fast at the end.
* Take any such fields pointwise orthogonal to the velocity of the emitter.
  Require their Gram determinant to tend to zero. For a timelike emitter this
  includes three fields: the square of the ordinary spatial volume in the rest
  space. For a null emitter this includes two fields: the square of the area
  in the screen (orthogonal modulo the tangent line; adding tangent multiples
  does not change Gram). We also give the Gb5 conclusion for one dimension
  less (thus for null emitters even for one field).

Recall why this tests all the usual Jacobi volumes on a smooth spacetime. (Context,
not a formalized equivalence.) On a geodesic on an open interval, these variation
fields are exactly Jacobi fields. Indeed, on compact subsegments one can express the
variation locally in the variation parameter by flowing the varied initial data,
so its derivative solves the linearized geodesic equation. Conversely one chooses
a smooth curve of initial data with the prescribed infinitesimal initial data (value
and covariant derivative), then varies using the smooth geodesic flow on its open
domain. This realizes any Jacobi solution by uniqueness. Also every screen Jacobi field
lifts: lift its initial data to orthogonal vectors and solve the full Jacobi equation.
Pairing with the geodesic tangent has second derivative zero by curvature symmetry,
so the solution stays orthogonal and projects to the desired field.
This remains valid on an open smooth region in an ambient spacetime (as in
our headlines); for the forward implication, continuity lets one shrink
the variation into this region.
-/

open Set Filter
open scoped Topology Matrix

variable {M : Mfd 4}

/-- Jacobi field by geodesic variation. We require C¹ (including velocity);
we test derivatives in charts (the vector `J` itself uses preferred frames).
For use along an open interval and with ambient atlas at least C². -/
def IsJacobiOn (g : Lor M) (γ : ℝ → Tangent M) (J : ℝ → V 4) (I : Set ℝ) : Prop :=
  ∃ (D : Set (ℝ × ℝ)) (F : ℝ × ℝ → Tangent M),
    IsOpen D ∧
    (∀ t ∈ I, (0, t) ∈ D ∧ F (0, t) = γ t) ∧
    ContinuousOn (fun p => (F p).base) D ∧
    (∀ u, g.GeoOn (fun t => F (u, t)) {t | (u, t) ∈ D}) ∧
    ∀ e, IsChart M 2 e →
      (∀ p ∈ D, (F p).base ∈ e.source →
        ContDiffAt ℝ 1 (fun q => (e (F q).base,
          jac M (flat 4) e (F q).base *ᵥ (F q).vec)) p) ∧
      ∀ t ∈ I, (γ t).base ∈ e.source →
        HasDerivAt (fun u => e (F (u, t)).base)
          (jac M (flat 4) e (γ t).base *ᵥ J t) 0

/-- Vanishing normal Jacobi volumes at parameter zero, testing on every open
tail of `(a,0)`. For `massive = true`, includes spatial 3-volume and 2-area;
otherwise screen area and length. The two orders in the orthogonality
condition agree by symmetry. -/
def JacobiCollapse (g : Lor M) (massive : Bool) (a : ℝ) (γ : ℝ → Tangent M) : Prop :=
  ∀ b, a ≤ b → b < 0 → ∀ k : ℕ, (if massive then 2 else 1) ≤ k → ∀ J : Fin k → ℝ → V 4,
    (∀ i, g.IsJacobiOn γ (J i) (Ioo b 0)) →
    (∀ i t, t ∈ Ioo b 0 →
      bil (g.mat (γ t).base) (γ t).vec (J i t) = 0 ∧
      bil (g.mat (γ t).base) (J i t) (γ t).vec = 0) →
    Tendsto (fun t => (Matrix.of fun i j =>
      bil (g.mat (γ t).base) (J i t) (J j t)).det) (𝓝[<] 0) (𝓝 0)

/-! ## Emitter criterion -/

/-- Emitter as in A(2). The curve is specified in phase space (second component =
velocity). Its domain here need only be an interval to the singular end, not maximal to
the past. Use with `massive` false (null) and true (unit timelike). `winding` is true in
Theorem A and the reflecting conclusion; Theorem C needs only arbitrarily large
curvature.

* The endpoint has finite affine parameter, normalized here to zero. In particular
  remaining parameter is `-t`.
* `jacobi` is volume collapse: vanishing normal Gram determinant for Jacobi fields
  (geodesic variations). In the null case take a pair in the normal hyperplane of
  the null direction, so the Gram determinant measures screen area squared.
* `k_fast` gives unbounded Kretschmann scalar even after multiplying by the squared
  remaining parameter; in particular there can be no endpoint event at the right
  end in a regular (`C²`) region.
* `winds` gives the specified fast blowup of the curvature invariant pair, covering
  all angles. Includes offsets such as the Weyl correction. See `Winds`
  for the orientation convention (choice of sign doesn't matter).

The further observations (light emitted along this geodesic) are specified separately.
-/
structure IsEmitter (g : Lor M) (U : Set M) (winding massive : Bool) (a : ℝ)
    (γ : ℝ → Tangent M) : Prop where
  neg : a < 0
  geo : g.GeoOn γ (Ioo a 0)
  mem : ∀ t ∈ Ioo a 0, (γ t).base ∈ U
  causal : ∀ t ∈ Ioo a 0, g.IsCausal (γ t)
  ne : ∀ t ∈ Ioo a 0, (γ t).vec ≠ 0
  norm : ∀ t ∈ Ioo a 0, g.normSq (γ t) = if massive then -1 else 0
  jacobi : g.JacobiCollapse massive a γ
  k_fast : ∀ B : ℝ, ∃ᶠ t in 𝓝[<] (0 : ℝ), B < t ^ 2 * |g.kretsch (γ t).base|
  winds : winding → g.Winds a (fun t => (γ t).base)

lemma IsEmitter.k {g : Lor M} {U : Set M} {winding massive : Bool} {a : ℝ}
    {γ : ℝ → Tangent M} (h : g.IsEmitter U winding massive a γ) (B : ℝ) :
    ∃ᶠ t in 𝓝[<] (0 : ℝ), B < |g.kretsch (γ t).base| := by
  have he : ∀ᶠ t in 𝓝[<] (0 : ℝ), t ^ 2 ≤ 1 :=
    (continuousAt_id.pow 2).continuousWithinAt.eventually (ge_mem_nhds (by simp))
  exact ((h.k_fast B).and_eventually he).mono fun _ hh =>
    hh.1.trans_le (mul_le_of_le_one_left (abs_nonneg _) hh.2)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor
