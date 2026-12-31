module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardPlace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gravity
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.Reduced

/-!
# Gauge choice and chamber encoding

Equation used in crossing the laser route, for both exact solution and
emission. Cartesian formulation in the radius-normalized variables of
`Render.Gravity`. See also the outbound seams and quotient equations of PRS.
Here:

* Use Cartesian background connection. `d` denotes the radius-normalized
  damping setting, `a` the radius-normalized target. Both in vector fields
  (coordinate four-component functions), though `a` represents a covector
  and the damping a contravariant half-density. Divide the components by
  radius in physical settings.
* The reduced equation lives in stress normalization (radius squared
  times contravariant-density Einstein tensor). Launch/gauge-command
  variations can be incorporated as target changes. Any solver-only
  finite-rank addition to the gauge stress operator is kept separate.
* Camera at `φ` is simply change of coordinates and change of variables
  to the chart code for the metric. The equation changes by an invertible
  stress multiplier. This applies to the outward chamber charts themselves
  (`outU`, `outS`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl EAlg EAlg.Reduced WJ Matrix
open Render (VField grav gravLin rj1)
open scoped Matrix.Norms.Elementwise

sb_fix_matrix

local notation "X4" => V 4
local notation "G" => Ten ℝ
local notation "M" => Mat 4 4
local notation "N" => Mat 10 10

/-! ## Cartesian reduced equation -/

/-- Gauge at normalized jet and zero target. -/
def gaugeFiber (d : X4) (g : Jet1 G) : X4 :=
  PDE.Ein.gauge (0, d, 0) (mat g.1) (fun i => mat (g.2 i))

/-- Constraint with zero target. Thus actual gauge constraint is `gau d g + a`. -/
def gau (d : VField) (g : Fabric) : VField :=
  puncture fun x => gaugeFiber (d x) (rj1 g x)

/-- Metric derivative of constraint at fixed settings. -/
def lin (d : VField) (g h : Fabric) : VField :=
  puncture fun x => fderiv ℝ (gaugeFiber (d x)) (rj1 g x) (rj1 h x)

/-- Gauge addition to stress, acting on normalized gauge jet.
`ξ` is the gradient of radius. The adjustment in the last slot accounts
for differentiating an inverse radius. -/
def cutFiber (ξ d : X4) (g : G) (c : Jet1 X4) : G :=
  Bfun (0, d, 0) g (c.1, fun i => c.2 i - (ξ i) • c.1)

def cut (d : VField) (g : Fabric) (c : VField) : Fabric :=
  puncture fun x => cutFiber (dir x) (d x) (g x) (rj1 c x)

/-- Reduced residual in Cartesian stress normalization. -/
def res (d a : VField) (g : Fabric) : Fabric :=
  grav g + cut d g (gau d g + a)

/-- Metric derivative at target `−gau d g`, target held fixed. -/
def band (d : VField) (g h : Fabric) : Fabric :=
  gravLin g h + cut d g (lin d g h)

/-! ## Camera data

`φ` maps chamber to Cartesian coordinates. We encode relative to log-scale
`ℓ` so physical metric = `exp (2 * ℓ) • decode code`. `J` is the chart-scaled
Jacobian. To pull back Cartesian settings, use instead Jacobian `X` and
Hessian scaled by inverse Cartesian radius.
-/

def codeFiber (J : M) (g : G) : G :=
  encode (pull (mat g) J)

/-- Linear conversion from Cartesian metric variation to camera variables. -/
def coatMat (J : M) (g : G) : N :=
  samples (fderiv ℝ (codeFiber J) g)

/-- Stress conversion (`EAlg.weigh`). -/
def stressMat (X : M) : N :=
  |X.det| • (pullMat X⁻¹)ᵀ

/-- Conversion from Cartesian stress to camera acceleration variables. -/
def feedMat (X : M) (u : G) : N :=
  (normE u)⁻¹ * stressMat X

def lensJ (φ : VField) (ℓ : X4 → ℝ) (y : X4) : M :=
  Real.exp (-ℓ y) • jacmat φ y

def lensX (φ : VField) (y : X4) : M :=
  (rad (φ y))⁻¹ • jacmat φ y

def lensH (φ : VField) (y : X4) : Hess X4 :=
  (rad (φ y))⁻¹ • (j2 φ y).2

def lensU (φ : VField) (ℓ : X4 → ℝ) (g : Fabric) (y : X4) : G :=
  codeFiber (lensJ φ ℓ y) (g (φ y))

def lensS (φ : VField) (d a : VField) (y : X4) : PDE.Ein.Settings :=
  pullS (lensX φ y) (lensH φ y) (a (φ y), d (φ y), 0)

def lensStress (φ : VField) (w : Fabric) (y : X4) : G :=
  stressMat (lensX φ y) *ᵥ w (φ y)

def lensCov (φ : VField) (v : VField) (y : X4) : X4 :=
  (lensX φ y)ᵀ *ᵥ v (φ y)

/-! ## Use in either chamber -/

def sigma (y : X4) : ℝ := 2 * y 0

def outU (b : Bool) (g : Fabric) (y : X4) : G :=
  encode (gout b g y)

def outS (b : Bool) (d a : VField) (y : X4) : PDE.Ein.Settings :=
  lensS (putAt b) d a y

def outL (b : Bool) (g : Fabric) (y : X4) : N :=
  coatMat (putJac b y) (g (putAt b y))

def outM (b : Bool) (g : Fabric) (y : X4) : N :=
  feedMat (lensX (putAt b) y) (outU b g y)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House
