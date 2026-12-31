module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPull
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorPull4
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorLinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorWeyl

/-!
# More operations of coordinate geometry

This file also collects the various definitions-only modules into one API:
`Curv`, `Pull` (connection pullback and density), `Pull4`, `Linear` (variation),
`Weyl`. For regularity and locality see `Core`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable {d e : ℕ}

/-- Gradient with index down (the differential). -/
def gradCov (f : X d → ℝ) (x : X d) : X d :=
  fun i => pd i f x

/-- Gradient with index up. -/
def gradVec (g : X d → Mat d) (f : X d → ℝ) (x : X d) : X d :=
  (g x).inv.mv (gradCov f x)

/-- Divergence of a vector. -/
def divV (g : X d → Mat d) (V : X d → X d) (x : X d) : ℝ :=
  (nablaV g V x).tr

/-- Pull back a vector field by a local diffeomorphism. -/
def pullVector (F : X d → X d) (V : X d → X d) (x : X d) : X d :=
  (jac F x).inv.mv (V (F x))

/-- Pull back a covector field. -/
def pullCovector (F : X d → X e) (ω : X e → X e) (x : X d) : X d :=
  (jac F x).tp.mv (ω (F x))

/-- Pullback of a covariant 3-tensor. -/
def Arr3.pull (T : Arr3 d) (A : Mat d e) : Arr3 e :=
  fun i j k => ∑ a, A a i * (T a).pull A j k

/-- Covariant derivative of a covariant 3-tensor; derivative index first. -/
def nabla3 (g : X d → Mat d) (T : X d → Arr3 d) (x : X d) : Arr4 d :=
  fun i j k l => pd i T x j k l -
    ∑ a, (christ g x a i j * T x a k l + christ g x a i k * T x j a l +
      christ g x a i l * T x j k a)

/-- Covariant derivative of a covariant 4-tensor; derivative index first. -/
def nabla4 (g : X d → Mat d) (T : X d → Arr4 d) (x : X d) : Fin d → Arr4 d :=
  fun i j k l m => pd i T x j k l m -
    ∑ a, (christ g x a i j * T x a k l m + christ g x a i k * T x j a l m +
      christ g x a i l * T x j k a m + christ g x a i m * T x j k l a)

/-- Tensor d'Alembertian. -/
def box2 (g T : X d → Mat d) (x : X d) : Mat d :=
  fun k l => ∑ i, ∑ j, (g x).inv i j * nabla3 g (nabla2 g T) x i j k l

/-- Vary just the metric in a divergence. -/
def dDiv2 (g h T : X d → Mat d) (x : X d) : X d :=
  fun k => ∑ i, ∑ j, ((g x).dInv (h x) i j * nabla2 g T x i j k -
    (g x).inv i j * ∑ a,
      (dChrist g h x a i j * T x a k + dChrist g h x a i k * T x j a))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
