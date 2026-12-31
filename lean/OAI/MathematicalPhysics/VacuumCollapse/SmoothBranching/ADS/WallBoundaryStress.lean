module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Stress at the reflecting wall

We define the boundary stress using the equivalent third-jet formula in any
chart (electric part of rescaled Weyl; ADb4.1). It is the cubic coefficient
in geodesic defining gauge.

Cylinder conformal Killing fields `ckv` and charge coordinates `ChargeVec`.
Integrals and conservation: see `Boundary.Charges`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise

/-- Trace, divergence identity and regularity of a wall stress. -/
structure IsStress (k : ℕ∞ω) (D : Set cyl) (τ : cyl → Mat 3 3) : Prop where
  isOpen : IsOpen D
  tensorAt : ∀ q ∈ D, cyl.TensorAt k τ q
  symm : ∀ q ∈ D, (τ q).IsSymm
  trace : ∀ q ∈ D, ((cylMetric q)⁻¹ * τ q).trace = 0
  div : ∀ q ∈ D, cyl.div cylMetric τ q = 0

/-- Jet size in the preferred cylinder chart at q. -/
def stressSize (j : ℕ) (τ : cyl → Mat 3 3) (q : cyl) : ℝ :=
  jnorm j (cyl.inChart τ (cyl.chart q)) (cyl.chart q q)

namespace Wall

variable {M : Mfd 4} (W : Wall M)

/-- Gradient of the defining function. At the wall, inward compact unit normal. -/
def normal (x : M) : V 4 :=
  M.gradUp W.h.mat W.Ω x

/-- Rescaled Weyl with indices lowered. At the wall we can take an ordinary
directional derivative in a fixed chart since the Weyl tensor vanishes there. -/
def rWeyl (x : M) : T4 4 :=
  if W.Ω x = 0 then
    fderiv ℝ (Coord.weyl (M.inChart W.h.mat (M.chart x))) (M.chart x x) (W.normal x)
  else
    (W.Ω x)⁻¹ • M.weyl W.h.mat x

/-- Stress before pulling back and correcting the representative. -/
def stress0 (x : M) : Mat 4 4 :=
  (-2 / 3 : ℝ) • Matrix.of fun i j =>
    eval4 (W.rWeyl x) (W.normal x) (Pi.single i 1) (W.normal x) (Pi.single j 1)

/-- Scale function for a conformal parametrization of the wall:
`f* h = (scale f)^2 • cylMetric`. -/
def scale (f : cyl → M) (q : cyl) : ℝ :=
  Real.sqrt (-(W.h.first cyl f q 0 0))

/-- Boundary stress on a parametrized piece (with cylinder representative). -/
def stressIn (f : cyl → M) (q : cyl) : Mat 3 3 :=
  W.scale f q • cyl.pullback M f W.stress0 q

/-- Boundary stress in the marking, set to zero outside `dom`. -/
def stress (U : Set M) : cyl → Mat 3 3 := by
  classical
  exact if _ : Nonempty M then (W.dom U).indicator (W.stressIn (W.param U)) else 0

end Wall

/-- Stress in representative coordinates, used wherever the representative is valid. -/
def Rep.stress (a : Rep) : cyl → Mat 3 3 := a.wall.stressIn cylMap

/-! ## Charge coordinates -/

/-- Time, angular (positive rotation about an axis), boost coupling the cosine time
axis with space, boost coupling the sine time axis with space. These coordinates are
used for both the Lie algebra and its dual. -/
abbrev ChargeVec := ℝ × V 3 × V 3 × V 3

namespace ChargeVec

def time (a : ℝ := 1) : ChargeVec := (a, 0, 0, 0)
def rot (b : V 3) : ChargeVec := (0, b, 0, 0)
def boost (u v : V 3) : ChargeVec := (0, 0, u, v)

def pair (x y : ChargeVec) : ℝ :=
  x.1 * y.1 + x.2.1 ⬝ᵥ y.2.1 + x.2.2.1 ⬝ᵥ y.2.2.1 + x.2.2.2 ⬝ᵥ y.2.2.2

def coeff (x : ChargeVec) (t : ℝ) : V 3 :=
  Real.cos t • x.2.2.1 + Real.sin t • x.2.2.2

def coeff' (x : ChargeVec) (t : ℝ) : V 3 :=
  (-Real.sin t) • x.2.2.1 + Real.cos t • x.2.2.2

end ChargeVec

/-- Cylinder conformal Killing fields. In ambient angular coordinates the
spatial part is `b × n + tanₙ(cos t • u + sin t • v)`. -/
def ckv (x : ChargeVec) (q : cyl) : V 3 :=
  let t : ℝ := q.1
  let n : sph 2 := q.2
  tx (x.1 + x.coeff' t ⬝ᵥ n.1)
    (((sph.round n)⁻¹ * (sph.frame n)ᵀ) *ᵥ (crossProduct x.2.1 n.1 + x.coeff t))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
