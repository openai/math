module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.CrossProduct
public import OAI.Analysis.AsymptoticField.GaugeSpace.Basic


namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace GaugeSpace
namespace DifferentialLayer

open Matrix

abbrev Der (A : Type) [CommRing A] := Derivation ℤ A A
abbrev Vec (A : Type) := Fin 3 → A
abbrev Mat3 (A : Type) := Matrix (Fin 3) (Fin 3) A
/-- Deformation gradient and its rate (independent for trial inputs). -/
abbrev Defo (A : Type) := Mat3 A × Mat3 A
/-- Relabel velocity and pressure potential. -/
abbrev State (A : Type) := Vec A × A

variable {A : Type} [CommRing A]

def grad (D : Vec (Der A)) (f : A) : Vec A :=
  fun i => D i f

def jacobian (D : Vec (Der A)) (Y : Vec A) : Mat3 A :=
  Matrix.of fun i j => D j (Y i)

/-- Material vorticity form. Applied to `v`, this matrix gives
`i_v β = β(v,·)`, insertion in the first slot. -/
def beta (F : Defo A) : Mat3 A :=
  F.1ᵀ * F.2 - F.2ᵀ * F.1

def gram (F : Defo A) : Mat3 A :=
  F.1ᵀ * F.1

/-- Divergence of the stress, using the adjugate as inverse. -/
def div (D : Vec (Der A)) (F S : Mat3 A) : Vec A :=
  fun i => ∑ j, ∑ k, F.adjugate k j * D k (S i j)

/-- Stress-divergence term pulled back as a covector. -/
def force (D : Vec (Der A)) (F S : Mat3 A) : Vec A :=
  Fᵀ *ᵥ div D F S

def odot (v w : Vec A) : Mat3 A :=
  vecMulVec v w + vecMulVec w v

/-- Differential of adjugate (polarization of quadratic). -/
def ladj (F dF : Mat3 A) : Mat3 A :=
  (F + dF).adjugate - F.adjugate - dF.adjugate

def divergence (D : Vec (Der A)) (u : Vec A) : A :=
  ∑ i, D i (u i)

def curl (D : Vec (Der A)) (u : Vec A) : Vec A :=
  ![D 1 (u 2) - D 2 (u 1), D 2 (u 0) - D 0 (u 2), D 0 (u 1) - D 1 (u 0)]

/-- Derivatives in physical positions, using adjugate as inverse. -/
def phys (D : Vec (Der A)) (F : Mat3 A) : Vec (Der A) :=
  fun i => ∑ j, F.adjugate j i • D j

/-- Momentum with source r. In nominal applications r is the launch
covector, constant in time; time-dependent sources are used in variation.
The stress term is integrated with positive sign. -/
def Mom (D : Vec (Der A)) (prim : A →+ A) (F : Mat3 A)
    (u : Vec A) (S : Mat3 A) (r : Vec A) : Prop :=
  curl D (Fᵀ *ᵥ u + (prim ∘ force D F S) - r) = 0

/-- Differential operators in a layer. -/
structure Cell (A : Type) [CommRing A] where
  /-- Full spatial derivative times wavelength. -/
  d : Vec (Der A)
  /-- Angular part of d. -/
  b : Vec (Der A)
  dt : Der A
  /-- Average over this layer's angles. -/
  avg : A →+ A
  /-- Retarded time integral. -/
  prim : A →+ A
  /-- Evaluation at time zero. -/
  init : A →+* A

namespace Cell

section

variable (c : Cell A)

def osc (a : A) : A :=
  a - c.avg a

/-- Independent of this layer's angles. -/
def slow (a : A) : Prop :=
  c.avg a = a

/-- Projects a trial parent deformation onto angle-independent fields. -/
def parent (F : Defo A) : Defo A :=
  (F.1.map c.avg, F.2.map c.avg)

def h (v : Vec A) : Vec A :=
  c.prim ∘ v

/-- Relabel Jacobian DQ, including the angular derivative. -/
def km (v : Vec A) : Mat3 A :=
  1 + jacobian c.d (c.h v)

/-- Time derivative of det DQ. -/
def detRate (v : Vec A) : A :=
  trace ((c.km v).adjugate * jacobian c.d v)

/-- Pack four equations into one state. The last component enforces zero
mean for the potential as well as the oscillatory determinant equation. -/
def pack (mean cov : Vec A) (detRt : A) (a : A) : State A :=
  (mean + (c.osc ∘ (cov - grad c.d a)), c.osc detRt + c.avg a)

end

/-! ## Full equations -/

section

variable [Algebra ℚ A] (c : Cell A)

/-- Taylor coefficients of the shift. For use on angle-independent f. -/
def tc (h : Vec A) : ℕ → A → A
  | 0 => id
  | n + 1 => fun f => (n + 1 : ℚ)⁻¹ • ∑ i, h i * tc h n (c.d i f)

/-- Taylor coefficients for pushing a density including the angle average. -/
def pc (h : Vec A) : ℕ → A → A
  | 0 => c.avg
  | n + 1 => fun f => - ((n + 1 : ℚ)⁻¹ • ∑ i, c.d i (pc h n (h i * f)))

variable [TopologicalSpace A]

/-- Taylor series for f(Q), on slow f. -/
def pull (h : Vec A) (f : A) : A :=
  ∑' n, c.tc h n f

/-- Integrated along the shift. -/
def bridge (h : Vec A) (f : A) : A :=
  ∑' n : ℕ, (n + 1 : ℚ)⁻¹ • c.tc h n f

/-- Taylor series for density pushforward and averaging (`𝒫`). -/
def push (h : Vec A) (f : A) : A :=
  ∑' n, c.pc h n f

/-- Parent Jacobian at Q. -/
def atQ (F : Defo A) (v : Vec A) : Mat3 A :=
  (c.parent F).1.map (c.pull (c.h v))

/-- Time derivative of `atQ`. -/
def rateQ (F : Defo A) (v : Vec A) : Mat3 A :=
  let P := c.parent F
  let sh := c.pull (c.h v)
  P.2.map sh + ∑ i, v i • P.1.map (sh ∘ c.d i)

/-- Deformation update in (RD1). -/
def child (F : Defo A) (v : Vec A) : Defo A :=
  (c.atQ F v * c.km v, c.rateQ F v * c.km v + c.atQ F v * jacobian c.d v)

def slip (F : Defo A) (v : Vec A) : Vec A :=
  c.atQ F v *ᵥ v

/-- Stress update in (RD1). S is child stress. -/
def stress (F : Defo A) (S : Mat3 A) (v : Vec A) : Mat3 A :=
  (S + vecMulVec (c.slip F v) (c.slip F v)).map (c.push (c.h v))

/-- Position increment (child minus parent) and its time derivative,
written in terms of parent Jacobian and rate. -/
def displ (F : Defo A) (v : Vec A) : Vec A × Vec A :=
  let P := c.parent F
  let h := c.h v
  (P.1.map (c.bridge h) *ᵥ h, c.slip F v + P.2.map (c.bridge h) *ᵥ h)

/-- On true motions this is the increment of material momentum,
modulo an exact covector. The last term adjusts the frozen version to exactly
match the first two terms of RD3 after freezing, even before taking curl. -/
def inc (F : Defo A) (v : Vec A) : Vec A :=
  let P := c.parent F
  let h := c.h v
  let Z := c.displ F v
  (c.child F v).1ᵀ *ᵥ Z.2 - P.2ᵀ *ᵥ Z.1 -
    (1 / 2 : ℚ) • grad c.d ((P.1 *ᵥ h) ⬝ᵥ (P.2 *ᵥ h))

/-- Covector `p` of RD3 using `inc`. Not the scalar fluid pressure. -/
def pressure (F : Defo A) (S : Mat3 A) (m v : Vec A) : Vec A :=
  c.inc F v - m + (c.prim ∘ force c.d (c.child F v).1 S)

/-- The residual to be zeroed. Encodes RD2 (using the determinant
*rate*) and RD3 (using `inc`; X.2 is the zero-mean potential whose gradient
is the oscillatory part of our `pressure`). -/
def res (F : Defo A) (S : Mat3 A) (m : Vec A) (X : State A) : State A :=
  c.pack (c.push (c.h X.1) ∘ X.1) (c.pressure F S m X.1) (c.detRate X.1) X.2

end

/-! ## Motions and convergence -/

variable (c : Cell A)

section

def velocity (Y : Vec A) : Vec A :=
  c.dt ∘ Y

def deform (Y : Vec A) : Defo A :=
  (jacobian c.d Y, jacobian c.d (c.velocity Y))

def Volume (Y : Vec A) : Prop :=
  (jacobian c.d Y).det = 1

def Momentum (Y : Vec A) (S : Mat3 A) (r : Vec A) : Prop :=
  Mom c.d c.prim (jacobian c.d Y) (c.velocity Y) S r

def Slow (v : Vec A) : Prop :=
  ∀ i, c.slow (v i)

variable [Algebra ℚ A] [TopologicalSpace A]

/-- Lift of a parent particle motion: Y_c = Y(Q). -/
def lift (Y v : Vec A) : Vec A :=
  c.pull (c.h v) ∘ Y

/-- Source at parent returned from child for the Momentum equation
(under the transfer hypotheses, including volume preservation). -/
def source (Y v r : Vec A) : Vec A :=
  (c.avg ∘ c.init ∘ r) +
    (c.prim ∘ ((jacobian c.d Y)ᵀ *ᵥ
      (c.push (c.h v) ∘
        ((jacobian c.d (c.lift Y v)).adjugateᵀ *ᵥ (c.dt ∘ r)))))

structure Converges (h : Vec A) : Prop where
  tc ⦃f⦄ : c.slow f → Summable (fun n => c.tc h n f)
  bridge ⦃f⦄ : c.slow f → Summable (fun n : ℕ => (n + 1 : ℚ)⁻¹ • c.tc h n f)
  pc (f) : Summable (fun n => c.pc h n f)

end

/-! ## Frozen equations and linearizations -/

def linDetRate (v w : Vec A) : A :=
  trace (ladj (c.km v) (jacobian c.d (c.h w)) * jacobian c.d v +
    (c.km v).adjugate * jacobian c.d w)

/-- Cell in which spatial derivatives retain only the fast part. -/
def frozen : Cell A :=
  { c with d := c.b }

/-- Frozen version of `child`. -/
def fChild (F : Defo A) (v : Vec A) : Defo A :=
  let P := c.parent F
  (P.1 * c.frozen.km v,
   P.2 * c.frozen.km v + P.1 * jacobian c.b v)

def linChild (F : Defo A) (v : Vec A) (dF : Defo A) (w : Vec A) : Defo A :=
  let P := c.parent F
  c.fChild dF v +
    (P.1 * jacobian c.b (c.h w),
     P.2 * jacobian c.b (c.h w) + P.1 * jacobian c.b w)

def fSlip (F : Defo A) (v : Vec A) : Vec A :=
  (c.parent F).1 *ᵥ v

/-- Frozen version of `stress`. -/
def fStress (F : Defo A) (S : Mat3 A) (v : Vec A) : Mat3 A :=
  (S + vecMulVec (c.fSlip F v) (c.fSlip F v)).map c.avg

def linStress (F : Defo A) (v : Vec A) (dF : Defo A) (dS : Mat3 A) (w : Vec A) : Mat3 A :=
  (dS + odot (c.fSlip F v) (c.fSlip dF v + c.fSlip F w)).map c.avg

/-- Frozen version of `displ`. -/
def fDispl (F : Defo A) (v : Vec A) : Vec A × Vec A :=
  ((c.parent F).1 *ᵥ c.h v, c.fSlip F v + (c.parent F).2 *ᵥ c.h v)

def linGram (F dF : Defo A) : Mat3 A :=
  dF.1ᵀ * F.1 + F.1ᵀ * dF.1

def linBeta (F dF : Defo A) : Mat3 A :=
  beta (F + dF) - beta F - beta dF

variable [Algebra ℚ A]

def fcLin (G B : Mat3 A) (v : Vec A) : Vec A :=
  G *ᵥ v + B *ᵥ c.h v

def fcQuad (G B : Mat3 A) (v w : Vec A) : Vec A :=
  (jacobian c.b (c.h v))ᵀ *ᵥ (G *ᵥ w + (1 / 2 : ℚ) • (B *ᵥ c.h w))

/-- RD3 covector before subtracting m, frozen and without final stress.
Parameters G = Fᵀ F and B = β here can be varied independently. -/
def fc (G B : Mat3 A) (v : Vec A) : Vec A :=
  c.fcLin G B v + c.fcQuad G B v v

def linFc (G B : Mat3 A) (v : Vec A) (dG dB : Mat3 A) (w : Vec A) : Vec A :=
  c.fc dG dB v + c.fcLin G B w + c.fcQuad G B w v + c.fcQuad G B v w

/-- Frozen version of `res`. -/
def fRes (F : Defo A) (S : Mat3 A) (m : Vec A) (X : State A) : State A :=
  let P := c.parent F
  c.frozen.pack (c.avg ∘ X.1)
    (c.fc (gram P) (beta P) X.1 - m +
      (c.prim ∘ force c.b (c.fChild F X.1).1 S))
    (c.frozen.detRate X.1) X.2

/-- First variation of fRes at zero S. -/
def lin (F : Defo A) (v : Vec A) (dF : Defo A) (dS : Mat3 A)
    (dm : Vec A) (dX : State A) : State A :=
  let P := c.parent F
  let dP := c.parent dF
  c.frozen.pack (c.avg ∘ dX.1)
    (c.linFc (gram P) (beta P) v (linGram P dP) (linBeta P dP) dX.1 - dm +
      (c.prim ∘ force c.b (c.fChild F v).1 dS))
    (c.frozen.linDetRate v dX.1) dX.2

/-- One-cell part of the linearization: vary only this cell's unknowns. -/
def pivot (F : Defo A) (v : Vec A) (dX : State A) : State A :=
  c.lin F v 0 0 0 dX

end Cell

/-! ## Lag coordinates

In the linearized last layer (Paper III, §RM.h2), change to displacement
components in the *child's* parcel frame. The linear equation now has the
same form as a linearized Euler momentum equation in labels: a
metric times velocity, plus a skew form acting on the integrated velocity,
equals a pressure gradient plus a given right-hand side.
-/

/-- Linearized momentum and divergence in lag coordinates. -/
def lagZ (D : Vec (Der A)) (prim : A →+ A) (G B : Mat3 A)
    (z : State A) : State A :=
  (G *ᵥ z.1 + B *ᵥ (prim ∘ z.1) - grad D z.2, trace (jacobian D z.1))

/-- Linear frame action (the scalar component is unchanged).
Velocity inputs transform as vectors; momentum outputs as covectors. -/
def rotate (r : Mat3 A) (z : State A) : State A :=
  (r *ᵥ z.1, z.2)

theorem rotate_rotate (r s : Mat3 A) (z : State A) :
    rotate r (rotate s z) = rotate (r * s) z := by
  simp only [rotate, mulVec_mulVec]

theorem rotate_one (z : State A) : rotate 1 z = z := by
  simp only [rotate, one_mulVec]

end DifferentialLayer

/-! ## Cell hypotheses

All quantitative estimates use log radii. The ring has an ambient
ultrametric norm; one can change to equivalent gauges for sharper
estimates. Equivalence constants are only used qualitatively.
-/

namespace Gauge

open DifferentialLayer

section

variable {A : Type} [AddCommGroup A]

def vec (g : Gauge A) : Gauge (Vec A) :=
  pi fun _ => g

def mat3 (g : Gauge A) : Gauge (Mat3 A) :=
  g.vec.vec

def defo (g : Gauge A) : Gauge (Defo A) :=
  g.mat3.prod g.mat3

def state (g : Gauge A) : Gauge (State A) :=
  g.vec.prod g

variable [SMul ℚ A]

/-- Stability under rational scalar multiplication in balls of fixed radius. -/
structure Stable (g : Gauge A) : Prop where
  smul (q : ℚ) ⦃x r⦄ : g.B x r → g.B (q • x) r

end

variable {A : Type} [CommRing A]

/-- Product estimates (also across different gauges). -/
structure Product (g h k : Gauge A) : Prop where
  mul ⦃x y p q⦄ : g.B x p → h.B y q → k.B (x * y) (p + q)

end Gauge

namespace DifferentialLayer

section Algebra

variable {A : Type} [CommRing A]

/-- Qualitative algebraic hypotheses on the cell operators. -/
structure Cell.Laws (c : Cell A) : Prop where
  avg_one : c.avg 1 = 1
  avg_mul_avg (x y) : c.avg (x * c.avg y) = c.avg x * c.avg y
  dd (i j) : Function.Commute (c.d i) (c.d j)
  bb (i j) : Function.Commute (c.b i) (c.b j)
  d_avg (i) : Function.Commute (c.d i) c.avg
  b_avg (i x) : c.b i (c.avg x) = 0
  avg_b (i x) : c.avg (c.b i x) = 0
  dt_prim (x) : c.dt (c.prim x) = x
  prim_dt (x) : c.prim (c.dt x) = x - c.init x
  dt_d (i) : Function.Commute c.dt (c.d i)
  dt_b (i) : Function.Commute c.dt (c.b i)
  dt_avg : Function.Commute c.dt c.avg
  prim_d (i) : Function.Commute c.prim (c.d i)
  prim_b (i) : Function.Commute c.prim (c.b i)
  prim_avg : Function.Commute c.prim c.avg

/-- Angular de Rham homotopy hypothesis. It only involves the fast derivative
`b`, though under separation estimates it gives exactness of oscillatory
closed covectors even for the true scaled gradient.
In applications use periodic primitives times algebraic lifts of the
angular directions, splitting into oscillations one angle at a time. -/
def Cell.FastHom (c : Cell A) (g : Gauge A) (p : ℝ) : Prop :=
  ∃ R : Vec (A →+ A),
    (∀ i, g.Cost g (R i) p) ∧
    (∀ i x, c.avg (R i x) = 0) ∧
    (∀ i j, Function.Commute (R i) (c.b j)) ∧
    (∀ x, ∑ i, c.b i (R i x) = c.osc x)

end Algebra

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [Algebra ℚ A]

/-- The module part of `Good`: bounds for a gauge on first variations. -/
structure Cell.ModuleGood (c : Cell A) (g h : Gauge A) (p gap : ℝ) : Prop
    extends product : Gauge.Product g h h where
  equiv : h.NormLike
  bound_avg : h.Cost h c.avg p
  bound_prim : h.Cost h c.prim p
  bound_init : h.Cost h c.init p
  bound_d (i) : h.Cost h (c.d i) p
  small (i) : h.Cost h (fun x => c.d i x - c.b i x) (-gap)

/-- Ultrametric submultiplicative gauge suited to rational algebras. -/
structure RingGauge (g : Gauge A) : Prop extends product : Gauge.Product g g g where
  rat (x) : g.B (algebraMap ℚ A x) 0
  equiv : g.NormLike

/-- `c.Good g p gap`: cell operations cost p (except time derivative).
The discrepancy of full and fast scaled gradients gains gap. -/
structure Cell.Good (c : Cell A) (g : Gauge A) (p gap : ℝ) : Prop
    extends c.Laws, RingGauge g, moduleGood : c.ModuleGood g g p gap where
  nn : 0 ≤ p
  pos : 0 < gap
  cont_dt : Continuous c.dt

/-- Basic hypotheses for the RD estimates in a single gauge,
including the required gap in relation to the unit cost `p`. -/
structure Cell.HasEstimates (c : Cell A) (base : Gauge A) (p g : ℝ) : Prop
    extends c.Good base p g where
  wide : 100 * p < g

end DifferentialLayer

/-! ## Graded estimates

Along a layer computation we use bounds depending on the current depth:
a `Stock` of gauges indexed by two integers.

More precisely, in `test a b` one should imagine testing after multiplying
by

    R(t)^a Q(t)^b,

with R(t) the current depth (relative to a baseline), Q(t) the same
relative to perhaps a different baseline; 1 ≤ R ≤ Q.
(`Q` here unrelated to the relabel used above.)
This notation works both for variable-depth computations and
for working with flat units by setting R=Q=1. Among other features it
helps express a *gain* of 1/Q for certain changes in deformation gradient.
-/

namespace LayerSplice

open DifferentialLayer

abbrev Knob (A : Type) := Vec A × State A
abbrev Inputs (A : Type) := Defo A × Mat3 A × Knob A
abbrev Outputs (A : Type) := Defo A × Mat3 A × State A

variable {A : Type}

/-- Stock of gauges in different units. -/
structure Stock (A : Type) [AddCommGroup A] where
  test : ℤ → ℤ → Gauge A

/-- Power in the diagonal scaling matrix D=diag(1,1,R^(-3)). -/
def tilt (i : Fin 3) : ℤ := if i = 2 then -3 else 0

theorem tilt_range (i) : -3 ≤ tilt i ∧ tilt i ≤ 0 := by unfold tilt; split <;> decide

theorem tilt_sum (i) : tilt i + tilt (i + 1) + tilt (i + 2) = -3 := by revert i; decide

/-- Use the same gauge throughout. -/
def Stock.flat [AddCommGroup A] (u : Gauge A) : Stock A := ⟨fun _ _ => u⟩

namespace Stock

variable [CommRing A] (s : Stock A)

/-- Relabel velocity, testing Q D⁻¹ v. -/
def v : Gauge (Vec A) := .pi fun i => s.test (-tilt i) 1

/-- Launch covector, testing Q R² D m. -/
def m : Gauge (Vec A) := .pi fun i => s.test (2 + tilt i) 1

def X : Gauge (State A) := s.v.prod (s.test 2 1)

def knob : Gauge (Knob A) := s.m.prod s.X

/-- Deformation gradient or its rate, testing R F D (and extra Q^b). -/
def columns (b : ℤ) : Gauge (Mat3 A) :=
  Gauge.pi fun _ => Gauge.pi fun j => s.test (1 + tilt j) b

def F : Gauge (Defo A) := (s.columns 0).prod (s.columns 0)

/-- Change in deformation. -/
def dF : Gauge (Defo A) := (s.columns 1).prod (s.columns 1)

/-- Stress. -/
def S : Gauge (Mat3 A) := (s.test 2 2).mat3

/-- Change in position or velocity. -/
def shift : Gauge (Vec A) := (s.test 1 1).vec

/-- The displacement pair. -/
def disp : Gauge (Vec A × Vec A) := s.shift.prod s.shift

def onState (f : A →+ A) : State A →+ State A where
  toFun x := (f ∘ x.1, f x.2)
  map_zero' := Prod.ext (funext fun _ => f.map_zero) f.map_zero
  map_add' _ _ := Prod.ext (funext fun _ => f.map_add ..) (f.map_add ..)

/-- Residual. First test averages, then oscillations. -/
def res (c : Cell A) : Gauge (State A) :=
  .inf (s.X.pullback (onState c.avg))
    ((s.m.prod (s.test 0 1)).pullback (onState (.id A - c.avg)))

def ins : Gauge (Inputs A) := s.F.prod (s.S.prod s.knob)

def outs (c : Cell A) : Gauge (Outputs A) := s.F.prod (s.S.prod (s.res c))

end Stock

section

variable [CommRing A] [Algebra ℚ A] (c : Cell A)

/-- Outputs: pass deformation forward, stress backward and test residual. -/
def result [TopologicalSpace A] : Inputs A → Outputs A :=
  fun (F, S, m, X) => (c.child F X.1, c.stress F S X.1, c.res F S m X)

def frozen : Inputs A → Outputs A :=
  fun (F, S, m, X) => (c.fChild F X.1, c.fStress F S X.1, c.fRes F S m X)

/-- Linearization of frozen outputs at zero child stress. -/
def lin (F : Defo A) (v : Vec A) : Inputs A → Outputs A :=
  fun (dF, dS, dm, dX) =>
    (c.linChild F v dF dX.1, c.linStress F v dF dS dX.1, c.lin F v dF dS dm dX)

end

section

variable [CommRing A]

/-- Closed balls, graded product estimates, and weakening. -/
structure Stock.Graded [TopologicalSpace A] (s : Stock A) : Prop where
  closed (a b r) : IsClosed {x | (s.test a b).B x r}
  one : (s.test 0 0).B 1 0
  mul ⦃a b c d x y p q⦄ :
    (s.test a b).B x p → (s.test c d).B y q → (s.test (a + c) (b + d)).B (x * y) (p + q)
  weaken ⦃a b c d x p⦄ :
    (s.test a b).B x p → d ≤ b → c + d ≤ a + b → (s.test c d).B x p

/-- Cell operator costs on all grades. Integration needs the grade
hypothesis `a + b ≥ 0`. -/
structure GradeCosts (s : Stock A) (c : Cell A) (p g : ℝ) : Prop where
  avg_cost (a b) : (s.test a b).Cost (s.test a b) c.avg p
  d_cost (a b i) : (s.test a b).Cost (s.test a b) (c.d i) p
  gap_cost (a b i) : (s.test a b).Cost (s.test a b) (fun x => c.d i x - c.b i x) (-g)
  prim_cost (a b) : 0 ≤ a + b → (s.test a b).Cost (s.test a b) c.prim p

end

variable [NormedCommRing A] [IsUltrametricDist A] [Algebra ℚ A]

/-- Graded cell hypotheses for the RD estimates. `base` (equivalent
to norm) is how we get convergence; the graded gauges might themselves
only bound special elements. Grade (0, 0) must be stronger than `base`. -/
structure Est.Bill (s : Stock A) (c : Cell A) (base : Gauge A) (p g : ℝ) : Prop
    extends c.HasEstimates base p g, GradeCosts s c p g where
  ok : s.Graded
  stable (a b) : (s.test a b).Stable
  base_bound ⦃x r⦄ : (s.test 0 0).B x r → base.B x r

end LayerSplice
end GaugeSpace

end

end OAI.Analysis.AsymptoticField
