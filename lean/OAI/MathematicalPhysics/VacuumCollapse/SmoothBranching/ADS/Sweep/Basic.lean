module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CoreAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius

/-!
# Compact sweeps for the reflecting problem: reduced system

We implement the compact PEC (parallel tractor / exterior curvature)
evolution of SB ADf and ADS xlocal using a Dirac reduction. As there,
we work in CEFE variables, with a Maxwell principal part on the curvature,
both for constructing solutions and for estimates. At the AdS wall this
principal part (augmented to Dirac) has an algebraic reflection, energy
conserving.

## Overview

* Here: a precise description of the system, also inhomogeneous, including
  wall boundary conditions. `Problem` encodes gauge and some parameters.
  `Problem.resid` and `Problem.gap` are the PDE and boundary residuals.
* The WP theory uses this system even with constraint-violating data.
  This is important e.g. for the estimates and finite regularity steps;
  smoothing needn't preserve constraints. We can even have a source in
  the reduced system (e.g. in auxiliary extensions).
* A separate step is constraint propagation: in domains of dependence
  of constrained data (and with no forcing), we recover full CEFE,
  hence Einstein.

## Variables and coordinates

Coordinates `p : V 4` with time `p 0`; `tx` for assembling. Arena `d : Drum`
(space-time tube). Usual case:

* All fields differentiated in these coordinates. Fields are defined
  through the wall. `∂ₜ` is coordinate threading; both `∂ₜ` and
  `dt` timelike (`Thread`).
* Compact metric determined by coframe, as in `Raw.metric`. `Raw`
  recovered from `State` using a given temporal gauge. Tractor first
  slot Ω as usual. In particular, in the AdS normalization the tractor has
  squared length 1 and where Ω>0 the physical metric has Ricci −3g
  for an exact solution.

One auxiliary parameter α replaces ∂₂,∂₃ by α∂₂,α∂₃ for the PDE,
and regards all components as measured in coordinates with those partials
(also coframe for threading test, etc.). We require α>0. This is convenient
for the scaling limits in ADh–i where we want to retain full angular regularity
uniformly as α goes to zero.

We may also multiply curvature by a parameter c when feeding back to
the Cartan equations: a normalization for resolving a small curvature
while keeping all variables at unit scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open CEFE Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Arena -/

/-- Spatial domain; hence by adjoining the time coordinate, also
the ambient space-time tube. -/
inductive Drum where
  | space
  | half
  | ball (r : ℝ) (pos : 0 < r)

namespace Drum

/-- The unit ball. -/
def unit : Drum := .ball 1 one_pos

def base : Drum → Set (V 3)
  | space => univ
  | half => {x | 0 ≤ x 0}
  | ball r _ => {x | rad x ≤ r}

def rim : Drum → Set (V 3)
  | space => ∅
  | half => {x | x 0 = 0}
  | ball r _ => {x | rad x = r}

def tube (d : Drum) : Set (V 4) := sp ⁻¹' d.base

def wall (d : Drum) : Set (V 4) := sp ⁻¹' d.rim

def project : Drum → V 3 → V 3
  | space => id
  | half => fun x => tx 0 (sp x)
  | ball r _ => fun x => (r / rad x) • x

/-- Projection from a collar. In particular one can use this in defining
tangential jet conditions on wall quantities, independent of extension. -/
def retract (d : Drum) (p : V 4) : V 4 :=
  tx (p 0) (d.project (sp p))

/-- Inward normal to the rim. -/
def normal : Drum → V 3 → V 3
  | space => fun _ => 0
  | half => fun _ => row3 1 0 0
  | ball r _ => fun x => (-r⁻¹) • x

/-- Inward conormal to the wall. -/
def conormal (d : Drum) (p : V 4) : V 4 :=
  join 0 (d.normal (sp p))

/-- Projection onto wall tangent. -/
def tang (d : Drum) (p : V 4) : Mat 4 4 :=
  let n := d.conormal p
  1 - Matrix.of (fun i j => n i * n j)

/-- Allowed angular parameter. -/
def Allows (d : Drum) (α : ℝ) : Prop :=
  0 < α ∧ (α = 1 ∨ d = .space ∨ d = .half)

end Drum

/-! ## Unknowns -/

/-- Transport variables: tractor and spatial Cartan connection. -/
abbrev Tr := Tcr × Sp3 TAlg

/-- Spin block: scalar and vector, both `LorAlg`-valued. -/
abbrev Spin := Frm LorAlg

def State := Tr × Spin
cefe_inst State as Tr × Spin

/-- Curvature two-form in coframe components. A convenient parametrization
of the diagonal part in mixed duality. **No** tracelessness or symmetry
imposed here. -/
def diagonal (v : Sp3 LorAlg) : Two LorAlg :=
  ((fun i => (v i).dual), v)

def curvature (m : Mat 4 4) (ψv : Spin) : Two LorAlg :=
  pull₂ m (diagonal (tail ψv))

namespace State

def tr (s : State) : Tr := s.1
def spin (s : State) : Spin := s.2

def I (s : State) : Tcr := s.tr.1
def A (s : State) (a : TAlg) : Frm TAlg := join a s.tr.2

/-- Auxiliary. Vanishes for constrained solutions. -/
def ψ (s : State) : LorAlg := s.spin 0
def v (s : State) : Sp3 LorAlg := tail s.spin

def cof (s : State) (a : TAlg) : Mat 4 4 := legsMat (legs (s.A a))
def r (s : State) (c : ℝ) (a : TAlg) : Two LorAlg :=
  c • curvature (s.cof a) s.spin

def raw (s : State) (c : ℝ) (a : TAlg) : Raw :=
  (s.I, s.A a, s.r c a)

end State

/-- Reverse encoding (unscaled c=1), assuming the diagonal property. -/
def encode (u : Raw) : State :=
  ((u.I, tail u.A), join 0 (pull₂ (u.cof)⁻¹ u.r).2)

/-! ## The operator

In the spin row the principal operator is (in coframe derivatives)

```
∂₀ ψ + div v
∂₀ v + grad ψ − dual curl v
```

The full spin equation uses in place of `d r` a torsion corrected
covariant derivative. More precisely, in the normalization c=1, α=1,
write `R = diagonal v`, `r = pull₂ m R`. Take the exterior residual G
and subtract the cyclic sum of

```
R(F.e ij, m _ k)
```

where `F.e` is torsion, and take the result in coframe components
(`pull₃ m⁻¹`); this is given explicitly below as the terms involving
`v` (before `flip3`). The subtraction exactly cancels all derivatives
of coframe.

The transport rows are `E₀, F₀ᵢ`.
-/

def flip3 (y : Tri LorAlg) : Spin := join (y 0) (-(tail y))

/-- Spin principal operator in coframe inputs. -/
def dirac (dψv : Frm Spin) : Spin :=
  let dR := fun i => diagonal (tail (dψv i))
  (fun i => dψv i 0) + flip3 (d₂ dR)

/-- Principal operator (∂₀ in transport block). Input in coordinate
partials, applied with the scaling already included if applicable. -/
def principal (m : Mat 4 4) (ds : Frm State) : State :=
  ((ds 0).tr, dirac (pull₁ m⁻¹ (fun i => (ds i).spin)))

/-- Torsion insertion in coframe components (takes a general vector-valued
two-form). -/
def torsionOp (T : Two (V 4)) (R : Two LorAlg) : Tri LorAlg :=
  cyc fun i j k => sum4 fun a => (T.get i j) a • R.get a k

/-- Spin lower order terms with connection in coframe components. -/
def lowerSpin (B : Frm TAlg) (ψv : Spin) : Spin :=
  let R := diagonal (tail ψv)
  let T := map₂ TAlg.e (tSquare B)
  (fun i => (B i).op (ψv 0)) + flip3 (opWedge B R - torsionOp T R)

def lowerTr (c : ℝ) (a : TAlg) (da : Frm TAlg) (s : State) : Tr :=
  (a.act s.I, fun i =>
    -(tail da i) + a.br (s.tr.2 i) - insertJ s.I ((s.r c a).1 i))

def lower (c : ℝ) (a : TAlg) (da : Frm TAlg) (s : State) : State :=
  (lowerTr c a da s, lowerSpin (pull₁ (s.cof a)⁻¹ (s.A a)) s.spin)

def slow (α : ℝ) : V 4 := row4 1 1 α α

def slowParts {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (f : V 4 → E) (p : V 4) : Frm E :=
  fun i => slow α i • parts f p i

/-! ## Boundary conditions

* Shadow: prescribed wall values of I, tangential A. Flat, parallel,
  normal-adapted.
* Parity of spin: with n the unit normal coming from I in frame
  variables, R is invariant under spatial reflection through n⊥ in
  all slots, and ψ is odd under reflection as Lorentz bivector.
-/

def Shadow := Tcr × Frm TAlg
cefe_inst Shadow as Tcr × Frm TAlg

def Shadow.I (z : Shadow) : Tcr := z.1
def Shadow.A (z : Shadow) : Frm TAlg := z.2
def Shadow.normal (z : Shadow) : V 3 := tail z.I.n
def Shadow.tr (z : Shadow) : Tr := (z.I, tail z.A)

def shadowOf (u : Raw) : Shadow := (u.I, u.A)

/-- On the wall we use adapted gauges, with unit normal the spatial part
of the tractor. -/
structure Adapted (I : Tcr) : Prop where
  Ω : I.Ω = 0
  s : I.s = 0
  time : I.n 0 = 0
  unit : dot (tail I.n) (tail I.n) = 1

/-- Shadow equations at a point of the wall. With allowed α and C¹ fields,
this only depends on tangential
components on the wall. -/
structure Law (d : Drum) (α : ℝ) (z : V 4 → Shadow) (p : V 4) : Prop where
  adap : Adapted (z p).I
  par_eq : pull₁ (d.tang p)
    (par (z p).I (z p).A (slowParts α (fun q => (z q).I) p)) = 0
  flat : pull₂ (d.tang p)
    (curv (z p).A (d₁ (slowParts α (fun q => (z q).A) p))) = 0

def mirror (n v : V 3) : V 3 := v - (2 * dot n v) • n

def mirrorLor (n : V 3) (M : LorAlg) : LorAlg :=
  (mirror n M.1, -mirror n M.2)

/-- Reflection involution for spin. The vector v represents the spatial
pairs, thus an extra minus from orientation reversal. -/
def mirrorSpin (n : V 3) (ψv : Spin) : Spin :=
  let v := tail ψv
  let vn := sum3 fun i => n i • v i
  join (-mirrorLor n (ψv 0))
    (fun i => -mirrorLor n (v i - (2 * n i) • vn))

def oddSpin (n : V 3) (ψv : Spin) : Spin :=
  (2 : ℝ)⁻¹ • (ψv - mirrorSpin n ψv)

/-- Restricted transport variables: tractor plus spatial tangential A. -/
def tangTr (d : Drum) (x : V 3) (a : Tr) : Tr :=
  let n := d.normal x
  let an := sum3 fun i => n i • a.2 i
  (a.1, fun i => a.2 i - n i • an)

def traceGap (d : Drum) (x : V 3) (z : Shadow) (s : State) : State :=
  (tangTr d x (s.tr - z.tr), oddSpin z.normal s.spin)

/-! ## Equations -/

/-- Problem coefficients and parameters. Inhomogeneity allowed to
depend also on Ω, useful when doing extensions (ADh). -/
structure Problem where
  a : V 4 → TAlg
  c : ℝ := 1
  α : ℝ := 1
  shadow : V 4 → Shadow := fun _ => 0
  force : V 4 × ℝ → State := fun _ => 0

namespace Problem

variable (P : Problem)

def raw (w : V 4 → State) (p : V 4) : Raw :=
  (w p).raw P.c (P.a p)

def cof (w : V 4 → State) (p : V 4) : Mat 4 4 :=
  (w p).cof (P.a p)

def metric (w : V 4 → State) (p : V 4) : Mat 4 4 :=
  (P.raw w p).metric

def source (w : V 4 → State) (p : V 4) : State :=
  P.force (p, (w p).I.Ω)

/-- Reduced PDE residual. -/
def resid (w : V 4 → State) (p : V 4) : State :=
  principal (P.cof w p) (slowParts P.α w p) +
  lower P.c (P.a p) (slowParts P.α P.a p) (w p) -
  P.source w p

/-- Boundary discrepancy. -/
def gap (d : Drum) (w : V 4 → State) (p : V 4) : State :=
  traceGap d (sp p) (P.shadow p) (w p)

/-- Acceptable wall data. -/
structure WallLaw (d : Drum) (p : V 4) : Prop where
  law : Law d P.α P.shadow p
  time : (P.shadow p).A 0 = P.a p
  tang_zero : tangTr d (sp p) (P.force (p, 0)).tr = 0

structure Valid (d : Drum) (p : V 4) : Prop where
  allows : d.Allows P.α
  cd_a : ContDiffAt ℝ 2 P.a p
  cd_force : ∀ τ, ContDiffAt ℝ 2 P.force (p, τ)
  cd_shadow : p ∈ d.wall → ContDiffAt ℝ 1 P.shadow p
  wallLaw : p ∈ d.wall → P.WallLaw d p

/-- Solution conditions at a point, including coefficient validity and wall
data where applicable. Usually imposed on a relative open set. -/
structure Sol (d : Drum) (w : V 4 → State) (p : V 4) : Prop where
  valid : P.Valid d p
  cd : ContDiffAt ℝ 2 w p
  thread : Thread (P.cof w p) 0
  eqn : P.resid w p = 0
  bc : p ∈ d.wall → P.gap d w p = 0

/-- Recovered full system and vanishing of the auxiliary (for α=1). -/
def Full (w : V 4 → State) (κ : ℝ) (p : V 4) : Prop :=
  Exact (P.raw w) κ p 0 ∧ (w p).ψ = 0

/-- Raw data at time 0 obtained from bottom data. -/
def data (b : V 3 → State) (x : V 3) : RawSp :=
  ((b x).raw P.c (P.a (tx 0 x))).spatial

/-- Initial constraints for recovering the full system (for α=1). -/
structure Initial (b : V 3 → State) (κ : ℝ) (x : V 3) : Prop where
  constraint : SliceCons (P.data b) x 0
  normEq : (b x).I.dot (b x).I = κ
  ψ : (b x).ψ = 0

end Problem

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep
