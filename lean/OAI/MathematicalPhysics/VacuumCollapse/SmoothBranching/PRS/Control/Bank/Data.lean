module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.ReducedAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Camera
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabLaserNormal

/-!
# Exterior acceleration variables

Coordinate choice for the matched wave histories of PRS (§§III–IV). We want to

* prescribe acceleration and wave increments once globally,
  in particular **not** solve an additional matching problem on the
  belt common to the two outward chambers;
* use ordinary single-phase deletion locally in either chamber; and
* match local (through-focus) expansions and the exterior one by
  **affine-linear** variable changes, even though both the equation and
  the variable changes to canonical wave coordinates
  (`EAlg.Reduced`) can be nonlinear.

Select an unknown `u`: ten components in Cartesian coordinates,
Cartesian metric perturbation to first order. The nonlinear decoding
exponentiates a scale selected by a linear functional; switching that
functional between chambers lets us realize exactly affine
changes to wave coordinates near either set of foci. On the acceleration
side switch the normalization of the principal symbol (it need not be
normalized to chamber time on the belt). The exterior acceleration,
including its version for modulated waves with eikonal term deleted, will
then be chamber-independent.

In this file:
* `Cell`, `Frame`, `Param`, `qform`: the fiber model for the equation in `u`.
* `Mint`: selecting coordinates and parameters from a (typically echoing)
  raw station, with calibrated constraint and stress, optionally with
  command and stress perturbations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Bank

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open WJ EAlg Matrix
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "X" => V 4
local notation "M" => Mat 4 4
local notation "N" => Mat 10 10
local notation "G" => Ten ℝ

/-! ## Unknown and frame -/

/-- Raw Cartesian metric and a functional extracting its scale. -/
abbrev Cell := G × G

/-- Decode in Cartesian coordinates. -/
def decode (c : Cell) (u : G) : G :=
  let r := c.2 ⬝ᵥ u
  Real.exp r • (c.1 + (u - r • c.1))

def gradDecode (c : Cell) (u : G) : N :=
  samples (fderiv ℝ (decode c) u)

/-- Include a scaled chart Jacobian. -/
abbrev Frame := Cell × M

def localMetric (f : Frame) (u : G) : M :=
  pull (mat (decode f.1 u)) f.2

/-- Chart's canonical code. -/
def encode (f : Frame) (u : G) : G :=
  Reduced.encode (localMetric f u)

/-- Fiber derivative of canonical code. -/
def link (f : Frame) (u : G) : N :=
  samples (fderiv ℝ (encode f) u)

/-! ## Principal normalization and parameters -/

/-- Weighted time covectors (in Cartesian basis, scaled by radius). -/
abbrev Charge := Bool → X

def lapse (ξ : X) (g : G) : ℝ :=
  - bil (mat g)⁻¹ ξ ξ

def den (q : Charge) (g : G) : ℝ :=
  ∑ b, lapse (q b) g

/-- Normalization for Cartesian stress (stress from acceleration). -/
def backing (c : Cell) (q : Charge) (u : G) : N :=
  den q (decode c u) • (dewitt (decode c u) * gradDecode c u)

abbrev ParamSpace := Jet2 Frame × (X × Charge) × Reduced.Param

/-- Fiber parameters: frame with derivatives;
chart's time, switching time;
parameters for canonical equation. -/
def Param := ParamSpace

namespace Param

instance : NormedAddCommGroup Param := inferInstanceAs (NormedAddCommGroup ParamSpace)
instance : NormedSpace ℝ Param := inferInstanceAs (NormedSpace ℝ ParamSpace)

set_option synthInstance.maxSize 512 in
instance : FiniteDimensional ℝ Param := inferInstanceAs (FiniteDimensional ℝ ParamSpace)

def mk (j : Jet2 Frame) (ξ : X) (q : Charge) (p : Reduced.Param) : Param :=
  (j, (ξ, q), p)

def val (p : Param) : ParamSpace := p

def jet (p : Param) := p.val.1
def frame (p : Param) := p.jet.1.1
def cell (p : Param) := p.frame.1
def time (p : Param) := p.val.2.1.1
def charge (p : Param) := p.val.2.1.2
def canon (p : Param) := p.val.2.2

end Param

/-- Pulse parameter, not affecting soundness or principal symbol. -/
def pulse (b : Jet1 X) (t : G) : Param :=
  .mk 0 0 0 (Reduced.pulse b t)

/-- Regular open domain. -/
structure Sound (p : Param) (u : G) : Prop where
  cart : Sliced (mat (decode p.cell u))
  sliced : Sliced (localMetric p.frame u)
  det : (link p.frame u).det ≠ 0
  time_pos : 0 < lapse p.time (decode p.cell u)
  den_pos : 0 < den p.charge (decode p.cell u)

/-- Normalization ratio. -/
def ratio (p : Param) (u : G) : ℝ :=
  lapse p.time (decode p.cell u) / den p.charge (decode p.cell u)

/-- Converts from canonical acceleration. -/
def via (p : Param) (u : G) : N :=
  ratio p u • (link p.frame u)⁻¹

/-! ## Equation

Canonical residual on the pushed-forward jet, then convert back the
acceleration. Reading off the coefficient functions yields a `QForm`;
homogeneity makes the verification convenient.
-/

local notation "D" => (Fin 4 → G)
local notation "Z" => Param × G

namespace Prolong

/-- First and second derivative of the change of unknown. -/
def L (z : Z) :=
  fderiv ℝ (Function.uncurry encode) (z.1.frame, z.2)

def H (z : Z) :=
  fderiv ℝ (fderiv ℝ (Function.uncurry encode)) (z.1.frame, z.2)

def both (p : Param) (s : ℝ) (d : D) (i : Fin 4) :=
  (s • p.jet.1.2 i, d i)

/-- Pushed-forward scaled jet. -/
def push (z : Z) (s : ℝ) (d : D) (h : Hess G) : Jet2 G :=
  let b := both z.1 s d
  ((encode z.1.frame z.2, fun i => L z (b i)),
    fun i j => L z (s^2 • z.1.jet.2 i j, h i j) + H z (b i) (b j))

/-- RHS in scaled equation (scale and gradient are one argument).
No Hessian of the unknown; only frame includes those. -/
def rhs (z : Z) (d : ℝ × D) : G :=
  via z.1 z.2 *ᵥ (Reduced.qform.form d.1).resid (z.1.canon, push z d.1 d.2 0)

/-- Quadratic dependence on (scale, gradient). -/
def polar (z : Z) :=
  (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ (rhs z)) 0

end Prolong

open Prolong ContinuousLinearMap in
/-- Wave equation in exterior variables. -/
def qform : QForm Param SymIx where
  a z := ratio z.1 z.2 • Reduced.psym (encode z.1.frame z.2)
  c z := polar z (1, 0) (1, 0)
  b z := (polar z (1, 0) + (polar z).flip (1, 0)).comp (inr ℝ ℝ D)
  q z := (polar z).bilinearComp (inr ℝ ℝ D) (inr ℝ ℝ D)

abbrev form := qform.form 1

/-! ## Coordinate selection -/

open House Cyl
open Render (VField grav)

/-- Pick a time covector, scaled by Cartesian radius.
Argument: chamber point. -/
def clock (b : Bool) (y : X) : X :=
  ((lensX (putAt b) y)⁻¹).row 0

/-- Switch acceleration normalization on the collar. -/
def charge (x : X) : Charge :=
  fun b => tint b x • clock b (getAt b x)

/-- The functional that reads off a spatial metric entry. -/
def strand (J : M) : G :=
  (pullMat J).row (ix 1 1)

/-- Switch scale on the collar as well. -/
def braid (x : X) : G :=
  ∑ b, tint b x • strand (putJac b (getAt b x))

def init (ℓ g : G) : Cell :=
  (g, (ℓ ⬝ᵥ g)⁻¹ • ℓ)

/-- Chamber pulse parameter for a Cartesian command and stress. -/
def dp (b : Bool) (β : VField) (τ : Fabric) (y : X) : Param :=
  pulse (j1 (lensCov (putAt b) β) y) (lensStress (putAt b) τ y)

/-- Raw station and damping. -/
structure Mint where
  g : Fabric
  d : VField

namespace Mint

variable (m : Mint)

structure Domain : Prop where
  g_cd : IsCd ∞ m.g
  d_cd : IsCd ∞ m.d
  cart (x : X) : x ≠ 0 → Sliced (met m.g x)
  chamber (b : Bool) (y : X) : rad (sp y) ≤ 0.139 → Sliced (gout b m.g y)

structure Echo (p : ℕ) : Prop where
  g_echo : Cyl.Echo p m.g
  d_echo : Cyl.Echo p m.d

def calib : VField := -gau m.d m.g

def baseStress : Fabric := grav m.g

def cell (x : X) : Cell := init (braid x) (m.g x)

/-- Decoded Cartesian metric. -/
def metric (u : Fabric) : Fabric :=
  puncture fun x => decode (m.cell x) (u x)

/-- Decoded variation. -/
def dMetric (u h : Fabric) : Fabric :=
  puncture fun x => gradDecode (m.cell x) (u x) *ᵥ h x

/-- Convert to Cartesian stress. -/
def back (u : Fabric) : X → N :=
  puncture fun x => backing (m.cell x) (charge x) (u x)

variable (b : Bool)

def frame (y : X) : Frame :=
  (m.cell (putAt b y), putJac b y)

def base : Fabric :=
  outU b m.g

def canon : X → Reduced.Param :=
  outParam b m.d m.calib m.baseStress

def par (y : X) : Param :=
  .mk (j2 (m.frame b) y) (clock b y) (charge (putAt b y)) (m.canon b y)

/-- Raw linearization in canonical coordinates. -/
def lc : X → LC SymIx ℝ :=
  outP b m.g m.d

/-- Raw linearization in exterior coordinates. -/
def localOp (y : X) : LC SymIx ℝ :=
  form.lin (m.par b y, 0)

def T : X → N :=
  outL b m.g

def «D» (y : X) : ℝ :=
  ratio (m.par b y) 0

def via (y : X) : N :=
  Bank.via (m.par b y) 0

/-- With additional command and source (added to constraint
and prescribed stress respectively). -/
def param (β : VField) (τ : Fabric) (y : X) : Param :=
  m.par b y + dp b β τ y

/-- Linearized acceleration in Cartesian variables. -/
def baseLin (u : Fabric) (β : VField) (τ : Fabric) : Fabric :=
  puncture fun x => (m.back 0 x)⁻¹ *ᵥ
    ((Render.gravLin m.g u + cut m.d m.g (lin m.d m.g u + β)) x - τ x)

end Mint

/-! ## Modulation jets

Input fields Cartesian, point of evaluation in chamber coordinates.
Use a *single* wavelength in all charts.
-/

/-- Arguments for the deleted residual `qform.Del`. -/
def Mint.args (m : Mint) (b : Bool) (p : ℝ) (u : Fabric) (φ : X → ℝ)
    (v : X × ℝ → G) (β : VField) (τ : Fabric) (z : X × ℝ) : QForm.Args Param SymIx :=
  ((p, m.param b β τ z.1, j2 (u ∘ putAt b) z.1), jCov (φ ∘ putAt b) z.1,
    jFast (fun y => v (putAt b y.1, y.2)) z)

/-- Increment argument for `qform.dDel`. -/
def dargs (b : Bool) (u : Fabric) (φ : X → ℝ) (v : X × ℝ → G)
    (β : VField) (τ : Fabric) (z : X × ℝ) : QForm.Args Param SymIx :=
  ((0, dp b β τ z.1, j2 (u ∘ putAt b) z.1), jCov (φ ∘ putAt b) z.1,
    jFast (fun y => v (putAt b y.1, y.2)) z)

/-- Slow eikonal. -/
def Eik (a : QForm.Args Param SymIx) : ℝ :=
  symb (qform.a (a.1.2.1, a.1.2.2.1.1)) a.2.1.1

def dEik (a : QForm.Args Param SymIx) : QForm.Args Param SymIx →L[ℝ] ℝ :=
  fderiv ℝ Eik a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Bank
