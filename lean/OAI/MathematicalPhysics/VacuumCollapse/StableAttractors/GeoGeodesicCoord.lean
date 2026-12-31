module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCurv

/-!
# Coordinate geodesic definitions

Local coordinate predicates. Regularity is supplied separately
(e.g. `MetricAt 1` for first-order connection calculus, 2 for
curvature or uniqueness of geodesics); metric representatives
should be suitably extended, not just defined on a closed set.
Curves themselves needn't be extended: we can use within-interval
derivatives.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable {d : ℕ} (G : X d → Mat d)

/-- Connection matrix Γ(v). -/
def conn (x v : X d) : Mat d :=
  fun i j => ∑ a, christ G x i a j * v a

/-- Curvature endomorphism R(v,w). -/
def curvOp (x v w : X d) : Mat d :=
  fun i j => (curvature (christ G) x i j).bil v w

namespace Coord

/-- The field `J` has covariant derivative `w` at `t` along a path
through `x` with tangent `v`. One-sided derivatives allowed. -/
def CovAt (x v : X d) (J : ℝ → X d) (w : X d) (I : Set ℝ) (t : ℝ) : Prop :=
  HasDerivWithinAt J (w - (conn G x v).mv (J t)) I t

/-- Analogous condition for a covector. -/
def CoAt (x v : X d) (p : ℝ → X d) (w : X d) (I : Set ℝ) (t : ℝ) : Prop :=
  HasDerivWithinAt p (w + (conn G x v).tp.mv (p t)) I t

/-- Parallel equation (expect `v` the velocity; that side condition isn't bundled). -/
def Parallel (x v J : ℝ → X d) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, CovAt G (x t) (v t) J 0 I t

/-- Affinely parametrized geodesic with velocity. -/
structure Geodesic (x v : ℝ → X d) (I : Set ℝ) : Prop where
  deriv : ∀ t ∈ I, HasDerivWithinAt x (v t) I t
  parallel : Parallel G x v v I

/-- Jacobi equation ∇J = K, ∇K = R(v,J)v (base geodesic condition separate). -/
structure Jacobi (x v J K : ℝ → X d) (I : Set ℝ) : Prop where
  first : ∀ t ∈ I, CovAt G (x t) (v t) J (K t) I t
  second : ∀ t ∈ I, CovAt G (x t) (v t) K ((curvOp G (x t) (v t) (J t)).mv (v t)) I t

/-- Geodesic Hamilton equations at a parameter value, with arbitrary
parametrization. Velocity equals the scalar `a` times the raised momentum. -/
structure HamAt (x p : ℝ → X d) (a : ℝ) (I : Set ℝ) (t : ℝ) : Prop where
  deriv : HasDerivWithinAt x (a • (G (x t)).inv.mv (p t)) I t
  momentum : CoAt G (x t) (a • (G (x t)).inv.mv (p t)) p 0 I t

/-- Null Hamilton equations; no nonzero/sign assumption. -/
structure NullAt (x p : ℝ → X d) (a : ℝ) (I : Set ℝ) (t : ℝ) : Prop extends
    HamAt G x p a I t where
  null : (G (x t)).inv.bil (p t) (p t) = 0

end Coord

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
