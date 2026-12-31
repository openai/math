module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoSTBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoord

/-!
# Geodesics in a spacetime

`S.Geodesic x v I` is the local predicate on a parameterized curve.
`S.times p v`, `S.shoot p v` and `S.shootVel p v` describe the domain,
positions, and velocities of the maximal geodesic with initial values
`p`, `v` (for metrics at least C²). The geodesic parameter is affine.

Use in a regular spacetime, on its points (e.g., start with p ∈ S.pts).
Vectors in this interface are represented relative to the arbitrary ambient
frame convention of `Atlas`. Covariant derivative means that the usual
coordinate equations hold in all charts, using chosen metric representatives.
In `Parallel` and `Jacobi`, the velocity (resp. geodesic) side condition isn't
bundled.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

set_option autoImplicit false

open Set

variable (S : ST)

/-- Covariant derivative of `J` along a path `x` equals `w` at `t`, with
`v` supplying the velocity of the path at `t`. Used in conjunction with
`S.TangentAt x v I t`. -/
def CovAt (x : ℝ → S) (v : X 4) (J : ℝ → X 4) (w : X 4) (I : Set ℝ) (t : ℝ) : Prop :=
  ∀ ⦃c⦄, c ∈ S.charts → x t ∈ c.dom →
    Coord.CovAt (c.repMetric 1 S.g) (c.coord (x t)) ((c.jac (x t)).mv v)
      (fun s => (c.jac (x s)).mv (J s)) ((c.jac (x t)).mv w) I t

/-- Parallel field along a curve with velocity `v`. -/
def Parallel (x : ℝ → S) (v J : ℝ → X 4) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, S.CovAt x (v t) J 0 I t

/-- Affinely parameterized geodesic on `I`, with velocity `v`. -/
structure Geodesic (x : ℝ → S) (v : ℝ → X 4) (I : Set ℝ) : Prop where
  tangent : S.Tangent x v I
  parallel : S.Parallel x v v I

/-- Curvature endomorphism `R(u,v)`. -/
def curvOp (p : S) (u v : X 4) : Mat 4 :=
  (S.g p).inv.mm (fun i j => (S.riem p i j).bil u v)

/-- Jacobi field `J` along a geodesic, with covariant derivative `K`. -/
structure Jacobi (x : ℝ → S) (v J K : ℝ → X 4) (I : Set ℝ) : Prop where
  first : ∀ t ∈ I, S.CovAt x (v t) J (K t) I t
  second : ∀ t ∈ I, S.CovAt x (v t) K ((S.curvOp (x t) (v t) (J t)).mv (v t)) I t

/-- Times reachable along a geodesic from these initial conditions. -/
def times (p : S) (v : X 4) : Set ℝ :=
  {t | ∃ x w, S.Geodesic x w (uIcc 0 t) ∧ x 0 = p ∧ w 0 = v}

/-- Position along the geodesic (when `t ∈ S.times p v`). -/
def shoot (p : S) (v : X 4) (t : ℝ) : S :=
  letI : Nonempty S := ⟨p⟩
  Classical.epsilon fun q =>
    ∃ x w, S.Geodesic x w (uIcc 0 t) ∧ x 0 = p ∧ w 0 = v ∧ x t = q

/-- Velocity along the geodesic (when `t ∈ S.times p v`). -/
def shootVel (p : S) (v : X 4) (t : ℝ) : X 4 :=
  Classical.epsilon fun u =>
    ∃ x w, S.Geodesic x w (uIcc 0 t) ∧ x 0 = p ∧ w 0 = v ∧ w t = u

/-- Parallel transport matrix from time 0 to `t ∈ S.times p v`. -/
def transport (p : S) (v : X 4) (t : ℝ) : Mat 4 :=
  Classical.epsilon fun A =>
    ∀ u, ∃ J, S.Parallel (S.shoot p v) (S.shootVel p v) J (uIcc 0 t) ∧
      J 0 = u ∧ J t = A.mv u

/-- Exponential map. -/
def exp (p : S) (v : X 4) : S := S.shoot p v 1

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST
