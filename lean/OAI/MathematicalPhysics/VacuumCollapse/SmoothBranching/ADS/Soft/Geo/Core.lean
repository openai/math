module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPolar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyRotation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas.PastLaunchCanvasEmpty

/-!
# Canonical lift of near-empty metrics

Compare ADS xlocal, especially the metric-to-connection construction
and Jacobi lift. Here a wall-adapted square root and a direct torsion solve
let us use one prescription for the extension through conformal infinity,
the auxiliary launch, and linearization.

Given a *compact* metric on the positive half with smooth Euler defect,
form a canonical representative in action variables:

* Use the same scale and parallel tractor as for the empty metric.
* Choose a Lorentz coframe by a near-identity square root, triangular
  at the wall so the tangential coframe depends only on the induced metric.
* Solve away torsion; this determines the connection preserving the tractor.
* Read off rescaled curvature.

Everything is local; divisions by `z` are interpreted by continuity.

* `lift`, `dlift` for frame-component metrics on ESU
* `Skin.rep`, `Skin.lin` for metrics in disk or polar coordinates
* `Skin.Fits`, `Skin.Pencil` for admissibility at a point

See the accompanying APIs for properties (regularity, exterior equations,
trace, symmetries, and quantitative machinery).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Action

namespace Recipe

/-! ## Coframe -/

/-- Choose a square-root section. Parameter `P` is the normal projector
on the wall and a taper of the corresponding projector away from it. -/
def biasMat (P h : Mat 4 4) : Mat 4 4 :=
  ((1 : ℝ) / 2) • (h + h * P - P * h)

/-- Metric in strain coordinates. `h` is symmetric for symmetric input metric. -/
def relax (P h : Mat 4 4) : Mat 4 4 :=
  ESU.eta + h + (biasMat P h)ᵀ * ESU.eta * biasMat P h

/-- Local inverse; choose the root nearest zero. -/
def strain (P g : Mat 4 4) : Mat 4 4 :=
  Classical.epsilon fun h =>
    relax P h = g ∧ ∀ k, relax P k = g → ‖h‖ ≤ ‖k‖

/-- Smooth choice of Lorentz coframe near identity. -/
def coframe (P g : Mat 4 4) : Mat 4 4 :=
  1 + ESU.eta * biasMat P (strain P g)

/-- Stabilizer tractor middle slot (spatial gradient of z). -/
def normal (p : ESU) : V 4 :=
  (ESU.I₀ p).n

def taper (n : V 4) : Mat 4 4 :=
  Matrix.vecMulVec n n

def coframeAt (p : ESU) (g : Mat 4 4) : Mat 4 4 :=
  coframe (taper (normal p)) g

/-! ## Neighborhood of validity

Take a ball on which the inverse branch works, some linear algebra
in the construction is nondegenerate, and there is room for branch
comparisons (for tangential projection and orthogonal symmetry).
-/

def rotation (e : Mat 4 4) (γ : Frm LorAlg) : Two (V 4) :=
  two fun i j => (γ i).act (e.col j) - (γ j).act (e.col i)

def pWedge (e : Mat 4 4) (a : Frm (V 4)) : Two LorAlg :=
  two fun i j => skew (a i) (e.col j) + skew (e.col i) (a j)

structure Ready (P g : Mat 4 4) : Prop where
  smooth : ContDiffAt ℝ ∞ (Function.uncurry strain) (P, g)
  metric : relax P (strain P g) = g
  positive (n : V 4) (hn : ‖n‖ ≤ 2) : -2 < n ⬝ᵥ (strain P g *ᵥ n)
  branch (Q R : Mat 4 4) (hq : ‖Q‖ ≤ 2) (hr : ‖R‖ ≤ 10) :
    let h := Rᵀ * strain P g * R
    strain Q (relax Q h) = h
  det : (coframe P g).det ≠ 0
  torsion : Function.Bijective (rotation (coframe P g))
  wedge : Function.Injective (fun a => hWedge (coframe P g).col (pWedge (coframe P g) a))

def Safe (r : ℝ) : Prop :=
  0 < r ∧ ∀ P g : Mat 4 4, ‖P‖ ≤ 2 → ‖g - ESU.eta‖ < r → Ready P g

def radius : ℝ := Classical.epsilon Safe

/-! ## Connection -/

/-- Divide by z, extending by continuity. -/
def divide {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ESU → E) (p : ESU) : E :=
  if ESU.z p = 0 then
    limUnder (𝓝[{q | ESU.z q ≠ 0}] p) (fun q => (ESU.z q)⁻¹ • f q)
  else
    (ESU.z p)⁻¹ • f p

/-- Algebraic numerator of the scale slot. -/
def scaleNum (n : V 4) (e : Mat 4 4) : Frm ℝ :=
  fun i => mdot (e.col i - ESU.leg i) n

def traceWedge (e : Mat 4 4) (w : Frm ℝ) : Two (V 4) :=
  two fun i j => w i • e.col j - w j • e.col i

/-- Solve for Lorentz slot given coframe, its exterior derivative and scale slot. -/
def spin (e : Mat 4 4) (de : Two (V 4)) (w : Frm ℝ) : Frm LorAlg :=
  Function.invFun (rotation e) (-(de + traceWedge e w))

/-- Part of the Schouten-slot numerator involving γ. -/
def spinNum (n : V 4) (γ : Frm LorAlg) : Frm (V 4) :=
  fun i => (γ i - (ESU.A₀ i).γ).act n

/-- Assemble connection from coframe, scale and Lorentz slots, and divided spin numerator. -/
def connection (e : Mat 4 4) (w : Frm ℝ) (γ : Frm LorAlg)
    (u : Frm (V 4)) : Frm TAlg :=
  fun i =>
    (w i, e.col i, (ESU.A₀ i).p - ((1 : ℝ) / 2) • (e.col i - ESU.leg i) - u i, γ i)

section
variable (g : ESU → Mat 4 4)

def frame (p : ESU) : Mat 4 4 :=
  coframeAt p (g p)

/-- Fixing the top tractor component determines scale slot. -/
def scale : ESU → Frm ℝ :=
  divide fun p => scaleNum (normal p) (frame g p)

/-- Vanishing torsion determines Lorentz slot. -/
def gamma (p : ESU) : Frm LorAlg :=
  spin (frame g p) (Ed₁ (fun q => (frame g q).col) p) (scale g p)

/-- Fixing middle tractor components determines remaining connection. -/
def conn (p : ESU) : Frm TAlg :=
  connection (frame g p) (scale g p) (gamma g p)
    (divide (fun q => spinNum (normal q) (gamma g q)) p)

/-- Rescaled curvature. -/
def field : ESU → Two LorAlg :=
  divide fun p => map₂ TAlg.γ (curv (conn g p) (Ed₁ (conn g) p))
end

/-- Encode connection and field, without auxiliary split potential yet. -/
def phase (p : ESU) (a : Frm TAlg) (r : Two LorAlg) : Phase :=
  ofSplit (ESU.I₀ p, a, r, 0)

end Recipe

/-! ## Canonical lift -/

/-- Canonical lift, local on ESU. Argument g is a compact metric in
canonical ESU frame components. -/
def lift (g : ESU → Mat 4 4) (p : ESU) : Phase :=
  Recipe.phase p (Recipe.conn g p) (Recipe.field g p)

/-- Variation by a straight pencil of frame metrics. -/
def dlift (g v : ESU → Mat 4 4) (p : ESU) : Phase :=
  deriv (fun t : ℝ => lift (g + t • v) p) 0

/-! ## Coordinates -/

/-- One of two charts covering the physical half:

* stereo disk
* exponential ("polar") Cartesian coordinates
-/
inductive Skin
  | disk
  | polar

namespace Skin
variable (s : Skin)

def chart : OpenPartialHomeomorph ESU (V 4) :=
  match s with
  | disk => ESU.stereo
  | polar => ESU.logChart

def dom : Set (V 4) :=
  match s with
  | disk => univ
  | polar => {v | rad (sp v) < Real.pi}

def showP : V 4 → ESU := s.chart.symm

def back : ESU → V 4 := s.chart

def z : V 4 → ℝ :=
  match s with
  | disk => defZ
  | polar => Canvas.factor 1

def bg : V 4 → Mat 4 4 :=
  match s with
  | disk => ADS.bg
  | polar => Canvas.emptyMetric

/-- Frame to coordinate components of vectors. -/
def toCoord (p : ESU) : Mat 4 4 :=
  SmoothBranching.jac ESU (flat 4) s.back p * ESU.frame p

/-- Coordinate to frame components. -/
def jac (x : V 4) : Mat 4 4 :=
  (s.toCoord (s.showP x))⁻¹

def framed (g : V 4 → Mat 4 4) (p : ESU) : Mat 4 4 :=
  pull (g (s.back p)) (s.toCoord p)

/-- Canonical representative from coordinate metric. -/
abbrev rep (g : V 4 → Mat 4 4) : ESU → Phase :=
  lift (s.framed g)

/-- Linearized representative. -/
abbrev lin (g v : V 4 → Mat 4 4) : ESU → Phase :=
  dlift (s.framed g) (s.framed v)

/-! ## Admissibility

Assume smooth extensions of compact metric and Euler defect.
Impose equations only on the physical side. -/

def physical (g : V 4 → Mat 4 4) (x : V 4) : Mat 4 4 :=
  (s.z x ^ 2)⁻¹ • g x

/-- Defect prescription on z positive. -/
def Euler (g r : V 4 → Mat 4 4) (x : V 4) : Prop :=
  Coord.ricci (s.physical g) x + (3 : ℝ) • s.physical g x = s.z x ^ 2 • r x

/-- Smallness condition, an open ball about η in frame components. -/
def Near (x : V 4) (g : Mat 4 4) : Prop :=
  ‖pull g (s.toCoord (s.showP x)) - ESU.eta‖ < Recipe.radius

structure Fits (s : Skin) (g r : V 4 → Mat 4 4) (x : V 4) : Prop where
  mem : x ∈ s.dom
  smooth : ContDiffAt ℝ ∞ g x
  resid : ContDiffAt ℝ ∞ r x
  near : s.Near x (g x)
  symm : ∀ᶠ y in 𝓝 x, 0 ≤ s.z y → (g y).IsSymm
  euler : ∀ᶠ y in 𝓝 x, 0 < s.z y → s.Euler g r y

/-- Straight pencil with jointly smooth defects. -/
structure Pencil (s : Skin) (g v : V 4 → Mat 4 4)
    (r : ℝ → V 4 → Mat 4 4) (x : V 4) : Prop where
  mem : x ∈ s.dom
  smooth : ContDiffAt ℝ ∞ g x
  var : ContDiffAt ℝ ∞ v x
  resid : ContDiffAt ℝ ∞ (Function.uncurry r) (0, x)
  near : s.Near x (g x)
  symm : ∀ᶠ y in 𝓝 x, 0 ≤ s.z y → (g y).IsSymm ∧ (v y).IsSymm
  euler : ∀ᶠ q : ℝ × V 4 in 𝓝 (0, x), 0 < s.z q.2 → s.Euler (g + q.1 • v) (r q.1) q.2

end Skin

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo
