module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCurv

/-!
# The mixed seam phase

For short propagation from a seam at ordinary (not optical) time `s`, we
use a single phase on the graph patch.

The mixed variables are endpoint spacetime event `x` and initial *spatial*
momentum `p`. On the seam the phase is `(X.tail x) · p`. Off the seam,
`dₓφ` gives the (future null) momentum at the endpoint; `dₚφ` gives the
spatial start point. The `mass` controls scalar focusing; also, after
restriction to an optical section, it will relate the mixed Hessian
determinant to the section flux.

These properties and the geometric descriptions below refer to the
short-ray regimes of `PhaseAPI`; the functions are totalized. The choice
of phase doesn't depend on any regime parameters.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam

set_option autoImplicit false

variable (G : X 4 → Mat 4) (s : ℝ)

/-- Event reached by tracing from spatial phase point `z` at seam time
`s` to time `t`. -/
def endpt (z : Ray.Phase 3) (t : ℝ) : X 4 :=
  Ray.event t (Ray.flow G 0 s t z)

/-- Trace from seam time with given spatial momentum and variable spatial
start position. Among starts reaching the target event, pick the nearest
to its spatial coordinate (a unique such nearest exists in the short-ray
regime). -/
def foot (q : X 4 × X 3) : X 3 :=
  let reaches := fun y =>
    Ray.Flows G 0 s (q.1 0) (y, q.2) ∧ endpt G s (y, q.2) (q.1 0) = q.1
  Classical.epsilon fun y =>
    reaches y ∧ ∀ z, reaches z → dist y (X.tail q.1) ≤ dist z (X.tail q.1)

/-- Homogeneous mixed phase, with fixed seam time. -/
def φ (q : X 4 × X 3) : ℝ :=
  foot G s q ⬝ᵥ q.2

variable (p : X 3) (x : X 4)

/-- The phase as an eikonal solution at fixed parameter `p`. -/
def plane : ℝ := φ G s (x, p)

/-- Future null covector at endpoint. -/
def cov : X 4 := fun i => pd i (plane G s p) x

/-- Raised null vector. -/
def vel : X 4 := (G x).inv.mv (cov G s p x)

/-- Jacobian of seam foot with respect to spatial endpoint. -/
def J : Mat 3 :=
  jac (fun y => foot G s (X.cons (x 0) y, p)) (X.tail x)

/-- Slice symmetrizer (squared scalar action weight). -/
def flux (g : Mat 4) (k : X 3) : ℝ :=
  √|g.det| * (Ray.vel g 0 k 0)

/-- Flux density per initial spatial volume. -/
def mass : ℝ :=
  √|(G x).det| * vel G s p x 0 / (J G s p x).det

/-- Mixed chart identities at a single endpoint (for fixed initial momentum).

In particular, the logarithmic derivative of `mass` along the raised null
vector is the box of the phase; this is why mass can be used to compensate
the scalar part of wave amplitude transport. -/
structure Valid : Prop where
  flows : Ray.Flows G 0 s (x 0) (foot G s (x, p), p)
  event : endpt G s (foot G s (x, p), p) (x 0) = x
  smooth_foot : CAt ⊤ (foot G s) (x, p)
  smooth_φ : CAt ⊤ (φ G s) (x, p)
  smooth : CAt ⊤ (plane G s p) x
  dp (i) : pd (.inr i) (φ G s) (x, p) = foot G s (x, p) i
  cov_eq : cov G s p x = Ray.cov (G x) 0 (Ray.flow G 0 s (x 0) (foot G s (x, p), p)).2
  null : (G x).inv.bil (cov G s p x) (cov G s p x) = 0
  future : 0 < vel G s p x 0
  trans : fderiv ℝ (fun y => foot G s (y, p)) x (vel G s p x) = 0
  jac_pos : 0 < (J G s p x).det
  smooth_mass : CAt ⊤ (mass G s p) x
  mass_pos : 0 < mass G s p x
  mass_transport :
    fderiv ℝ (mass G s p) x (vel G s p x) = mass G s p x * box G (plane G s p) x

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam
