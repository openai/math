module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing.Definitions
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Radial crossing setup

We work at one fixed trial and an associated continuous dichotomy
(`Lab`). Here are core variables and the physical-space model. Also
internal predicates marking major steps.

Phase-space geometry and PDO analysis produce a `Trace`
obeying the physical-space model up to lower-order errors. Transport
and recurrence yield an invariant `Obstruction`, capturing all
failure to cross the critical value. Finally the seam pulses force this
obstruction (assuming pulse flux vanishes) to be zero: in a past zoom limit, they furnish a complete
family of tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology Cyl ER Wave Wave.HF
open Ray (Phase)
open scoped Matrix.Norms.Elementwise Accelerate

abbrev EndR := Matrix IdS IdS ℝ
abbrev Probe := X 3 → Ten ℝ
abbrev FVec := V 3 IdS
abbrev HH := H 3 IdS

structure Lab where
  c : Source.Config
  ready : c.Ready
  T : Render.Trial c
  good : T.Good
  red : T.frozen.Red T.metric T.L T.v.κ c.r
  A : WeakField
  split : ∃ C, Split T.wave T.metric true T.L (-1) C A
  south : Orbit
  ns : NorthSouth (T.G .inner) T.L T.horizon T.mark.orbit south

namespace Lab

variable (m : Lab)

abbrev L := m.T.L
abbrev H := m.T.horizon
abbrev g := m.T.G .inner
abbrev κ := m.T.v.κ
abbrev q := m.T.wave.prin
abbrev p := Wave.ham m.q

/-- Critical level relative to r. -/
def d : ℝ := m.T.s - m.c.r

/-! ## Phase radial set -/

abbrev lift := horLift .inner m.H

abbrev turn := horFlow .inner m.g m.H

/-- Radial lift in sign e, unit frequency. -/
def unit (e : Bool) (t : ℝ) (x : X 3) : Phase 3 :=
  Ray.dil (sign e) (m.lift t x)

/-- Parametrization by direction and frequency, |y| = frequency. -/
def Z (e : Bool) (t : ℝ) (y : X 3) : Phase 3 :=
  Ray.dil (len y) (m.unit e t y)

/-- Frequency factor on the radial set, depending on the angle only. -/
def ratio (s t : ℝ) (x : X 3) : ℝ :=
  Ray.freq (traj m.q true s t (m.lift s x))

/-- Motion in the y coordinates. -/
def slide (s t : ℝ) (y : X 3) : X 3 :=
  (len y * m.ratio s t y) • m.turn s t y

/-- Phase transport generator at level r. -/
def gen (e : Bool) (t : ℝ) (z : Phase 3) : EndR :=
  bmat m.T.wave e t z +
    (m.c.r * freqRate (m.p e t) z) • (1 : EndR)

/-! ## Model on punctured space

The ray model acts by radial dilation in log-radius. Choose the scale
so that the lift to cotangent space agrees with the phase ray flow
on the radial set.
-/

def b (t : ℝ) (x : X 3) : ℝ :=
  Real.log (len x / m.H (X.cons t x))

/-- Pairing of radial dilation field with negative unit momentum. -/
def radial (t : ℝ) (x : X 3) : ℝ :=
  - ((m.lift t x).1 ⬝ᵥ (m.lift t x).2)

def scale (s t : ℝ) (x : X 3) : ℝ :=
  m.radial s x / (m.ratio s t x * m.radial t (m.turn s t x))

def move (s t : ℝ) (x : X 3) : X 3 :=
  Real.exp (m.scale s t x * m.b s x) • (m.lift t (m.turn s t x)).1

def vel (t : ℝ) (x : X 3) : X 3 :=
  deriv (fun u => m.move t u x) t

def U (s t : ℝ) (x : X 3) : EndR :=
  weightedTransport m.T.wave true m.c.r s t (m.lift s x)

/-- Primal generator matrix restricted to the radial set. -/
def B (t : ℝ) (x : X 3) : EndR :=
  m.gen true t (m.lift t x)

/-- Dichotomy projection onto slow at the seam. -/
def P (x : X 3) : EndR := m.A 0 (m.lift 0 x)

end Lab

def halfJac (f : X 3 → X 3) (x : X 3) : ℝ :=
  Real.sqrt |(fderiv ℝ f x).det|

def divField (v : X 3 → X 3) (x : X 3) : ℝ :=
  ∑ i, pd i v x i

def halfD (v : X 3 → X 3) (ψ : Probe) (x : X 3) : Ten ℝ :=
  fderiv ℝ ψ x (v x) + (divField v x / 2) • ψ x

/-- Localizer to a horizon collar. -/
def cuff (x : X 3) : ℝ :=
  Real.smoothTransition (2 - 400 * (len x - 0.25)^2)

namespace Lab

variable (m : Lab)

/-- Model adjoint evolution read by tests: testing ∂w against ψ
reduces to testing w against G ψ up to smoother errors. -/
def G (t : ℝ) (ψ : Probe) : Probe :=
  fun x => halfD (m.vel t) ψ x - (m.B t x).mulVec (ψ x)

/-- Half-density transport, with the level-r matrix. -/
def push (s t : ℝ) (ψ : Probe) : Probe :=
  fun x =>
    if x = 0 then 0
    else
      let y := m.move t s x
      halfJac (m.move t s) x • (m.U s t y).mulVec (ψ y)

def past (n : ℕ) : ℝ := -(n * m.L)

def proj (ψ : Probe) : Probe :=
  fun x => (m.P x).mulVec (ψ x)

/-- Coefficient reconstructing velocity. -/
def u (t : ℝ) (x : X 3) : ℝ :=
  cuff x / (2 * Real.sqrt ((m.q (X.cons t x)).quad (m.lift t x).2))

/-- Coefficient vector reconstructing displacement. -/
def vec (t : ℝ) (x : X 3) : X 3 :=
  (-m.u t x) • (m.vel t x + (2:ℝ) • (m.q (X.cons t x)).d)

/-- Physical test for both displacement and velocity at the seam. -/
def view (a b : Probe) : Probe :=
  fun x => fderiv ℝ a x (m.vec m.L x) + m.u m.L x • b x

end Lab

/-! ## Tests -/

structure FineTest (ψ : Probe) : Prop where
  reg : COn 40 ψ univ
  compact : HasCompactSupport ψ
  off : (0 : X 3) ∉ tsupport ψ

/-- Radial dilation derivative. -/
def dilDer (ψ : Probe) : Probe :=
  fun x => deriv (fun t => ψ (Real.exp t • x)) 0

/-- Same with half-density correction. -/
def D (ψ : Probe) : Probe :=
  fun x => dilDer ψ x + (3 / 2 : ℝ) • ψ x

/-- Continuous compactly supported with continuous radial derivative. -/
structure Test (ψ : Probe) : Prop where
  cont : Continuous ψ
  compact : HasCompactSupport ψ
  off : (0 : X 3) ∉ tsupport ψ
  deriv (x : X 3) : HasDerivAt (fun t => ψ (Real.exp t • x)) (dilDer ψ x) 0
  contDer : Continuous (dilDer ψ)

def size {E : Type} [NormedAddCommGroup E] (ψ : X 3 → E) : ℝ :=
  Real.sqrt (∫ x, ‖ψ x‖ ^ 2)

/-- Anisotropic norm. -/
def bound (ψ : Probe) : ℝ := size ψ + size (D ψ)

structure Functional (W : Probe → ℂ) : Prop where
  add {φ ψ} : Test φ → Test ψ → W (φ + ψ) = W φ + W ψ
  bd : ∃ C : ℝ, ∀ ψ, Test ψ → ‖W ψ‖ ≤ C * bound ψ

structure TorTest (ψ : Probe) : Prop where
  reg : COn 60 ψ univ
  per : Torus.Per ψ

def coeff (ψ : Probe) : FVec :=
  fun i => Torus.fcr (fun x => ψ x i)

/-- Test a torus field on the collar. -/
def look (w : FVec) (ψ : Probe) : ℂ :=
  HH.pair w (coeff (Torus.roll fun x => cuff x • ψ x))

/-! ## Major steps -/

namespace Lab

variable (m : Lab)

/-- A functional reading seam data modulo smoother terms. -/
def Reads (f h : FVec) (W : Probe → ℂ) : Prop :=
  HH.Has (-2) f ∧ HH.Has (-1) h ∧
    ∃ C : ℝ, ∀ a b, TorTest a → TorTest b →
      ‖HH.pair f (coeff a) + HH.pair h (coeff b) - W (m.view a b)‖ ≤
        C * (HH.norm 1 (coeff a) + HH.norm 0 (coeff b))

/-- A field with the physical model as leading evolution. -/
structure Trace (w w' : ℝ → FVec) : Prop where
  reg : HH.ContOn (-1) w (Icc 0 m.L)
  reg' : HH.ContOn (-2) w' (Icc 0 m.L)
  der : Der (Icc 0 m.L) w w'
  jump : HH.Has 0 (w m.L - w 0)
  eqn : ∃ C : ℝ, ∀ t ∈ Icc 0 m.L, ∀ ψ, FineTest ψ →
    ‖look (w' t) ψ - look (w t) (m.G t ψ)‖ ≤ C * size ψ
  bd : ∃ C : ℝ, ∀ ψ, FineTest ψ →
    ‖look (w m.L) ψ‖ ≤ C * bound ψ

/-- Invariant obstruction on anisotropic tests, seeing only slow data. -/
structure Obstruction (W : Probe → ℂ) : Prop extends Functional W where
  invariant (n : ℕ) (ψ) : Test ψ → W (m.push (m.past n) 0 ψ) = W ψ
  slow (ψ) : Test ψ → W (m.proj ψ) = W ψ

end Lab

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Crossing
