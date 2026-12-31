module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoord

/-!
# Transport and Jacobi coordinates on phase variations
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray

set_option autoImplicit false

variable {n : ℕ} (G : X (n+1) → Mat (n+1)) (μ : X (n+1) → ℝ)

/-- Full covector on the mass shell. -/
def momentum (t : ℝ) (z : Phase n) : X (n+1) :=
  cov (G (event t z)) (μ (event t z)) z.2

/-- Full velocity (raised momentum). -/
def velocity (t : ℝ) (z : Phase n) : X (n+1) :=
  vel (G (event t z)) (μ (event t z)) z.2

/-- Factor between slice-time tangent vector and full velocity.
Converts slice-time to affine time for constant `μ`. -/
def tick (t : ℝ) (z : Phase n) : ℝ :=
  clock (G (event t z)) (μ (event t z)) z.2

/-- Parallel transport along the ray in slice time. -/
def transport (s t : ℝ) (z : Phase n) : Mat (n+1) :=
  (Ode.flow (fun u y =>
    (rhs G μ u y.1, - (conn G (event u y.1) (event 1 (rhs G μ u y.1))).mm y.2))
    s t (z, Mat.one _)).2

/-- Base-change matrix for variations in a frame whose zeroth column
is the full velocity. -/
def jbase (F : Mat (n+1)) : Mat n := F.inv.slice

/-- Vertical correction for covariant phase variations. -/
def Γdot (t : ℝ) (z : Phase n) : Mat n :=
  fun i j => ∑ k, momentum G μ t z k * christ G (event t z) k i.succ j.succ

/-- Jacobi coordinates. Position: take components in the frame and drop the zeroth
component. Momentum: correct to covariant derivative before changing frame (by inverse
transpose). In `Geo.Ray.Jacobi` we connect this prescription to components of the
covariant variation of the full velocity in the constant-mass case, and derive the
Jacobi system in slice time. -/
def jcoord (t : ℝ) (z : Phase n) (F : Mat (n+1)) (w : Phase n) : Phase n :=
  ((jbase F).mv w.1, (jbase F).inv.tp.mv (w.2 - (Γdot G μ t z).mv w.1))

def unjcoord (t : ℝ) (z : Phase n) (F : Mat (n+1)) (w : Phase n) : Phase n :=
  let u := (jbase F).inv.mv w.1
  (u, (jbase F).tp.mv w.2 + (Γdot G μ t z).mv u)

/-- Tidal matrix with `k = F[:,0]`; sign for `η' = tidal ⋅ X`. -/
def tidal (x : X (n+1)) (F : Mat (n+1)) : Mat n :=
  let k := F.tp 0
  fun i j => (G x).bil (F.tp i.succ) ((curvOp G x k (F.tp j.succ)).mv k)

/-- Jacobi system RHS in a parallel frame, affine time. -/
def jrhs (x : X (n+1)) (F : Mat (n+1)) (w : Phase n) : Phase n :=
  (((G x).pull F).inv.slice.mv w.2, (tidal G x F).mv w.1)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray
