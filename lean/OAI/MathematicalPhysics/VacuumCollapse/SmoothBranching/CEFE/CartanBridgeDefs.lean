module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.Cap
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.Basic

/-!
# Bridge between the two Cartan representations

Here:
* The CEFE components as matrices/vectors
* Stress to source-current
* Metric and divided tensors read from CEFE fields
* Packing Cartan connection, tractor and divided tensor as CEFE fields

Signature `(-+++)`. A norm-square `κ` of the parallel tractor corresponds
to cosmological constant `-3κ`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Cartan

/-! ## Slot conversions -/

def Tcr.vec (i : Tcr) : V 6 := tx i.Ω (tx i.s i.n)
def Tcr.ofVec (v : V 6) : Tcr := (v 0, middle v, v 1)

def LorAlg.mat (m : LorAlg) : Mat 4 4 :=
  let b := m.1
  let r := m.2
  Matrix.of <| row4
    (join 0 b)
    (row4 (b 0) 0 (-r 2) (r 1))
    (row4 (b 1) (r 2) 0 (-r 0))
    (row4 (b 2) (-r 1) (r 0) 0)

/-- Read off slots from an η-skew matrix. -/
def LorAlg.ofMat (m : Mat 4 4) : LorAlg :=
  (sp (m.col 0), row3 (m 3 2) (m 1 3) (m 2 1))

def TAlg.mat (a : TAlg) : Mat 6 6 :=
  let negLow (v : V 4) := row4 (v 0) (-v 1) (-v 2) (-v 3)
  Matrix.of <| Fin.cons
    (tx a.lam (tx 0 (negLow a.e))) (Fin.cons
    (tx 0 (tx (-a.lam) (negLow a.p)))
    (fun i => tx (a.p i) (tx (a.e i) (a.γ.mat i))))

/-- Read off slots from a τ-skew matrix. -/
def TAlg.ofMat (a : Mat 6 6) : TAlg :=
  (a 0 0, middle (a.col 1), middle (a.col 0),
   .ofMat (Matrix.of fun i j => a i.succ.succ j.succ.succ))

/-! ## Source convention -/

/-- Current of the matter tensor `s` (covariant).
If `g=eᵀηe`, the physical Einstein tensor is meant to be
`3κ • (Ω⁻² • g) + Ω² • s`.

We include the signed determinant; index `i` is spacetime, return value internal `V 4`.
-/
def current (e : Mat 4 4) (s : Mat 4 4) : Current :=
  let gi := (pull (eta 4) e)⁻¹
  fun i => e.det • (e * gi * s * gi).col i

/-! ## CEFE to Cap -/

def Raw.conn (x : Raw) : Fiber := fun i => (x.A i).mat

def Raw.metric (x : Raw) : Mat 4 4 :=
  pull (eta 4) x.cof

def Raw.d (x : Raw) : T4 4 :=
  fun l k i j => pull (eta 4 * (x.r.get i j).mat) x.cof l k

/-- Cap determined by CEFE fields. -/
def cap (u : V 4 → Raw) : Cap where
  g z := (u z).metric
  Ω z := (u z).I.Ω
  d z := (u z).d

/-! ## Reverse conversion -/

/-- Pack a (skew) connection, tractor and divided tensor at a point.
The last is recoverable if skew in both pairs and coframe invertible. -/
def pack (a : Fiber) (i : V 6) (d : T4 4) : Raw :=
  (.ofVec i, fun j => .ofMat (a j), two fun s t =>
    let w := Matrix.of fun l k => d l k s t
    .ofMat (eta 4 * pull w (coframe a)⁻¹))

/-! ## Interface to geometric equations -/

/-- Pointwise CEFE equations (for sufficiently regular fields). -/
structure Exact (u : V 4 → Raw) (κ : ℝ) (z : V 4) (Y : Current) : Prop where
  det : (u z).cof.det ≠ 0
  normEq : (u z).I.dot (u z).I = κ
  eqn : unsplitAt u z Y = 0

/-- Pull back CEFE fields and simultaneously change gauge.
Assumes `jacmat y` nonsingular, `H` a tractor gauge.
Conventions: new metric is square of `factor (H z)` times pullback metric;
new scale tractor is `H` times the old one at the mapped point. -/
def transform (u : V 4 → Raw) (y : V 4 → V 4) (H : V 4 → Mat 6 6) (z : V 4) : Raw :=
  pack (changeGauge (pullback (fun x => (u x).conn) y) H z)
    (H z *ᵥ (u (y z)).I.vec) (factor (H z) • pull4 (u (y z)).d (jacmat y z))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE
