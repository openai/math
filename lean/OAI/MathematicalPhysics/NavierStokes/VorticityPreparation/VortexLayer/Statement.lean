module

public import OAI.Analysis.IncompressibleFlow.Vorticity.PeriodicEvolution
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Pulse
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.ChartDefs
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Profiles
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.VortexLayer

open Filter Set _root_.MeasureTheory
open scoped ContDiff FastVector

/-! ## The two fluids and the units

We prepare a viscous solution to agree to high accuracy with an ideal
Euler solution at the end of a program of harmonic pulses. We compare
them in suitable coordinates attached to a thin tube which is unwound
by the pulses.
-/

/-- Sufficient number of global derivatives in the input data. -/
def din (h : ℕ) := h + 86

/-- Flag for the two equations being compared. -/
inductive Fluid
  | euler
  | visc
  deriving DecidableEq, Inhabited

/-- Numerical parameters (exponents detailed in `VortexLayerTheorem`).
`G` for geometric costs; `κ` for the bandwidth; `P` input bounds; `Rf` final
depth; `A` the **weight** n^(A/2); `S` depth at planar Euler launch;
`V` inverse diffusion length. -/
structure Param where
  G : ℝ
  κ : ℝ
  P : ℝ
  Rf : ℝ
  A : ℝ
  S : ℝ
  V : ℝ
  two_G : 2 ≤ G
  G_κ : G ≤ κ
  κ_P : κ ≤ P
  P_Rf : P ≤ Rf
  one_A : 1 ≤ A
  Rf_S : Rf < S
  two_V : 2 ≤ V
  S_Vpow : S ≤ V ^ (0.0001 : ℝ)

/-- Fraction of the sup-norm gain we retain when trading one
spatial derivative for better control. -/
def interpShare (h : ℕ) : ℝ := 0.01 / (h + 1)

/-- Comparison gain: a power of `V⁻¹`. -/
def Param.gain (p : Param) := p.S ^ (-1e-15 : ℝ)

/-- Comparison gain at the endpoint: a power of the inverse S,
for fixed output order h. -/
def Param.endpointGain (p : Param) (h : ℕ) : ℝ :=
  p.S ^ (-1e-15 * interpShare h)

namespace Param

variable (p : Param)

/-- Logarithmic rate of unwinding. -/
def gamma : ℝ := 0.68 * Real.log p.V - Real.log p.Rf

/-- Nominal depth as a function of time. -/
def R (t : ℝ) : ℝ := p.Rf * Real.exp (p.gamma * (1 - t))

/-- Time of planar Euler launch. -/
def ts : ℝ := 1 - (Real.log p.S - Real.log p.Rf) / p.gamma

def start : Fluid → ℝ
  | .euler => p.ts
  | .visc => 0

/-- Time interval of definition of each fluid. -/
def I (f : Fluid) : Set ℝ := Set.Icc (p.start f) 1

/-- Viscosity. -/
def nu : Fluid → ℝ
  | .euler => 0
  | .visc => (p.V ^ 2)⁻¹

/-- Longitudinal differentiation length. The viscous choice is used
for endpoint comparison; prescribing a longer scale too for the Euler
evolution is part of the proof strategy. -/
def d (f : Fluid) (t : ℝ) : ℝ :=
  match f with
  | .euler => p.V ^ (-0.5 : ℝ)
  | .visc => (p.V * p.R t ^ 2)⁻¹

/-- Error threshold, exponentially small for `a > 0`. -/
def eps (a : ℝ) : ℝ := Real.exp (-(p.G ^ a))

/-- Geometric budget for the common schedule. -/
def geom : ℝ := p.G ^ (0.001 : ℝ)

/-- Max length of sums in the carrier list. -/
def length : ℕ := ⌈p.G ^ (20 : ℝ)⌉₊

end Param

/-! ## Targets

We design a common program for the whole class. Frequency conventions,
probe markings, real scalar profile `profile Λ f`: see `Carriers`, `CarrierOK`,
`Target`. `ZPer p.κ⁻¹` is periodicity along the tube (coordinate z).
-/

/-- A strip of labels. -/
def Param.strip (p : Param) (b : ℝ) : Set R3 :=
  {x | ‖hor x‖ ≤ b * Real.sqrt p.κ}

/-- The local domains for band decompositions. -/
def cylinder (X : R2) (r : ℝ) : Set R3 :=
  {x | ‖hor x - X‖ ≤ r}

/-- Admissibility of target envelopes (Paper I, display `ascent:target`).

`JetBoundOn k σ r ...` tests a sum of norms of derivatives through order
k weighted by `r^j / (j!)^σ`. Thus we impose horizontal Gevrey bounds
and separate fixed-order vertical bounds. -/
structure Target.Good (f : Target) (Λ : Carriers) (p : Param) (h : ℕ) (σ : ℝ) : Prop where
  horiz (a : ℝ) (ha : a ∈ Λ.base) (z : ℝ) (j : ℕ) :
    JetBoundOn j σ (p.κ ^ (-0.98051 : ℝ)) (fun X => f a (put X z)) univ
      (p.P / p.A ^ (Λ.probe a).natAbs)
  vertical (a : ℝ) (ha : a ∈ Λ.base) (X : R2) :
    JetBoundOn (din h + 4) 1 1 (fun z => f a (put X z)) univ (Real.sqrt p.S)
  per : ∀ a ∈ Λ.base, ZPer p.κ⁻¹ (f a)
  support : ∀ a ∈ Λ.base, Function.support (f a) ⊆ p.strip 1

/-- No nonzero carriers locally, with a margin. -/
def Target.Silent (f : Target) (Λ : Carriers) (X : R2) : Prop :=
  ∀ a ∈ Λ.base, a ≠ 0 → EqOn (f a) 0 (cylinder X 100)

/-! ## Schedule and perturbation

The spatial torus has side `L`; we use periodic lifts. `s.c.F` is the
volume chart (wound tube; see `ChartBound`); `s.H` the reference velocity.
Actual imposed velocity: the pulses `s.h`. Allow incident velocity with
measurable time dependence.
-/

abbrev Field := ℝ → R3 → R3

/-- Schedule: period, workspace radius, reference velocity and chart, and
prescribed velocity. -/
structure Schedule where
  L : ℝ
  r : ℝ
  H : Field
  c : Chart
  h : Field

namespace Schedule

def workspace (s : Schedule) := Metric.ball (0 : R3) s.r

/-- Conditions on the chart and velocities. Parametrized by geometric budget
and precision. Does not include the constraint on using pulses. -/
structure OK (s : Schedule) (p : Param) (K prec : ℝ) : Prop where
  r_one : 1 ≤ s.r
  room : s.r ≤ s.L / 10
  cost : s.L ≤ K
  dom : s.c.dom = {x | ‖hor x‖ < 100 * Real.sqrt p.κ}
  per : s.c.per = p.κ⁻¹
  depth : s.c.R = p.R
  chart : ChartBound s.c (Icc 0 1) K
  image : ∀ t ∈ Icc 0 1, ∀ x ∈ s.c.dom, ‖s.c.F t x‖ ≤ s.r - 1
  motion : ∀ t ∈ Icc 0 1, ∀ x ∈ s.c.dom,
    HasDerivWithinAt (fun u => s.c.F u x) (s.H t (s.c.F t x)) (Icc 0 1) t

  H_reg : CxPer ∞ s.L s.H (Icc 0 1)
  H_div : ∀ t ∈ Icc 0 1, coordDivergence (s.H t) = 0
  H_jet : ∀ t ∈ Icc 0 1, ∀ j, JetBoundOn j 2 K⁻¹ (s.H t) univ K
  h_reg : CxPer ∞ s.L s.h (Icc 0 1)
  h_div : ∀ t ∈ Icc 0 1, coordDivergence (s.h t) = 0
  error : ∀ t ∈ Icc 0 1, ∀ j, JetBoundOn j 2 K⁻¹ (s.h t - s.H t) univ prec

end Schedule

open PotentialSynthesis in
/-- Pulses of harmonic gradients on the workspace. The pulse count and
inverse slot lengths are at most `K`; see `TrainOn.count` (in `Score`).
Slots are open, with silent collars by `Profile.supp`.
Since the generator of each pulse is sampled from `s.h` (see
`TrainOn.pulse`), it satisfies the instantaneous constraints.
Thus only four possible instruments; the scalar coefficient is
bounded by `4*K` (evaluate at (1/2,1/2,1/2), using `OK.r_one`). -/
structure Schedule.Harmonic (s : Schedule) (K : ℝ) : Prop where
  profile : Profile envelope
  positive : 0 < K
  train : Pulsed envelope 0 1 K s.h
  instantaneous (t : ℝ) : s.h t ∈ BasicOn s.workspace
  bound (t : ℝ) (x : R3) : ‖s.h t x‖ ≤ K

/-- The real incident perturbation, and optionally velocity and impulse-source
defects in the viscous equation. -/
structure Env where
  w : Field
  defV : Field
  src : Field

/-- Prescribed environment (cf. Paper I `ascent:environment`).

`Reg` will be `MeasPer`: spatial regularity and periodicity, and
measurable time dependence. `w_global`: we need the `R^(-1.3)`
smallness globally only through order five; a very crude allowance suffices
at higher orders. On the workspace we do need the all-order Gevrey bounds.
-/
structure Env.Good (e : Env) (p : Param) (s : Schedule) (h : ℕ) (σ : ℝ)
    (Reg : ℕ → ℝ → Field → Set ℝ → Prop) : Prop where
  w_reg : Reg (din h) s.L e.w (Icc 0 1)
  w_div : ∀ t ∈ Icc 0 1, coordDivergence (e.w t) = 0
  w_global : ∀ t ∈ Icc 0 1, JetBoundOn 5 1 1 (e.w t) univ (p.P * p.R t ^ (-1.3 : ℝ))
  w_crude : ∀ t ∈ Icc 0 1, JetBoundOn (din h) 1 1 (e.w t) univ ((p.eps 1)⁻¹ / 4)
  w_local : ∀ t ∈ Icc 0 1, ∀ j,
    JetBoundOn j σ p.P⁻¹ (e.w t) s.workspace (p.P * p.R t ^ (-1.3 : ℝ))
  defV_reg : Reg (din h) s.L e.defV (Icc 0 1)
  defV_div : ∀ t ∈ Icc 0 1, coordDivergence (e.defV t) = 0
  defV_tiny : ∀ t ∈ Icc 0 1, JetBoundOn (din h) 1 1 (e.defV t) univ (p.eps 40)
  src_reg : Reg (din h) s.L e.src (Icc 0 1)
  src_tiny : ∀ t ∈ Icc 0 1, JetBoundOn (din h) 1 1 (e.src t) univ (p.eps 40)

/-! ## Running a preparation -/

/-- One experiment (both viscous and Euler). `init` gives initial impulses. -/
structure Run where
  p : Param
  s : Schedule
  env : Env
  init : Fluid → R3 → R3

namespace Run
variable (r : Run)

def defect : Fluid → Field
  | .visc => r.env.defV
  | .euler => 0

def source : Fluid → Field
  | .visc => r.env.src
  | .euler => 0

def ambient (f : Fluid) : Field := r.s.h + r.env.w + r.defect f

end Run

/-- An affine family, for the first variation. -/
structure Line extends Run where
  denv : Env
  dinit : Fluid → R3 → R3

def Env.addDirection (e : Env) (a : ℝ) (d : Env) : Env where
  w := e.w + a • d.w
  defV := e.defV + a • d.defV
  src := e.src + a • d.src

/-- Run the experiment at another value of the variation parameter. -/
def Line.atPar (l : Line) (a : ℝ) : Run where
  p := l.p
  s := l.s
  env := l.env.addDirection a l.denv
  init := l.init + a • l.dinit

lemma Line.atPar_zero (l : Line) : l.atPar 0 = l.toRun := by
  simp only [atPar, Env.addDirection, zero_smul, add_zero]

/-- A rule for choosing viscous initial impulses, for one carrier list.
Only the restriction to admissible targets will matter. -/
abbrev Rule := Target →ₗ[ℝ] (R3 → R3)

/-- A target, incident perturbation and defects, and a variation direction
for all of them. This defines an affine line of experiments via the rule for
choosing initial data. -/
structure Request where
  f : Target
  env : Env
  df : Target
  denv : Env

/-- Admissibility of a request. -/
structure Request.Good (q : Request) (p : Param) (s : Schedule) (Λ : Carriers)
    (h : ℕ) (σ : ℝ) (Reg : ℕ → ℝ → Field → Set ℝ → Prop) : Prop where
  target : q.f.Good Λ p h σ
  dir : q.df.Good Λ p h σ
  env : q.env.Good p s h σ Reg
  denv : q.denv.Good p s h σ Reg

def Request.silent (q : Request) (Λ : Carriers) (X : R2) : Prop :=
  q.f.Silent Λ X ∧ q.df.Silent Λ X

/-- Euler initial impulse: push the target one-form into the physical workspace. -/
def planar (p : Param) (s : Schedule) (Λ : Carriers) (f : Target) : R3 → R3 :=
  s.c.push s.L p.ts fun x =>
    profile Λ f x • transp ((fderiv ℝ (s.c.F p.ts) x).inverse) ez

namespace Rule

def initial (r : Rule) (p : Param) (s : Schedule) (Λ : Carriers) (f : Target) :
    Fluid → R3 → R3
  | .euler => planar p s Λ f
  | .visc => r f

def line (r : Rule) (p : Param) (s : Schedule) (Λ : Carriers) (q : Request) : Line where
  p := p
  s := s
  env := q.env
  denv := q.denv
  init := r.initial p s Λ q.f
  dinit := r.initial p s Λ q.df

/-- Initial bounds and support of the viscous data produced by the rule. -/
def InitialBounds (r : Rule) (p : Param) (s : Schedule) (Λ : Carriers)
    (h : ℕ) (σ : ℝ) : Prop :=
  ∀ f : Target, f.Good Λ p h σ →
    SpatiallyPeriodic ∞ s.L (r f) ∧
    Function.support (r f) ⊆ s.c.inside s.L 0 (p.strip 2) ∧
    (∀ x, ‖r f x‖ ≤ p.V ^ (-4 / 3 : ℝ)) ∧
    (∀ x, ‖biotSavart s.L (curl (r f)) x‖ ≤ p.V ^ (-4 / 3 : ℝ)) ∧
    (∀ x, ‖curl (r f) x‖ ≤ p.V ^ (-2 / 3 : ℝ))

end Rule

/-- The line really uses the prescribed launches in the variation too. -/
lemma Rule.line_init (r : Rule) (p : Param) (s : Schedule) (Λ : Carriers)
    (q : Request) (a : ℝ) :
    ((r.line p s Λ q).atPar a).init = r.initial p s Λ (q.f + a • q.df) := by
  funext f
  change r.initial p s Λ q.f f + a • r.initial p s Λ q.df f = _
  cases f
  case visc =>
    simp only [Rule.initial, map_add, map_smul]
  case euler =>
    funext x
    simp only [Rule.initial, planar, Pi.add_apply, Pi.smul_apply, Chart.push]
    split
    · rw [profile_add, profile_smul, Pi.add_apply, Pi.smul_apply, add_smul, smul_assoc]
    · rw [smul_zero, add_zero]

/-! ## Comparing representations

A finite, real form of the local horizontal Fourier representations.
-/

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Local horizontal coefficient filters by finite sampling in a disk
of radius 3/2. Use real weights for the two components (false and true).
Thus each map to the wave coefficients at the current height is
real-linear, the same at every height. -/
structure Analyzer (X : R2) where
  ι : Type
  [finite : Fintype ι]
  point : ι → R2
  weight : R2 → Bool → ι → ℝ
  bound : ∀ k b i, |weight k b i| ≤ 1
  localize : ∀ k b i, weight k b i ≠ 0 → ‖point i - X‖ ≤ 3/2

attribute [instance] Analyzer.finite

def Analyzer.table {X : R2} (a : Analyzer X) (f : R3 → E) : WaveTable E :=
  fun k z =>
    let c := fun b => (Fintype.card a.ι : ℝ)⁻¹ • ∑ i, a.weight k b i • f (put (a.point i) z)
    (c false, c true)

/-- Comparison of representations at center X, with **common** filters.
`A` is the weight n^(A/2); we give amplitudes with factors `A^(-|m|)` and
`A^(-.96 |m|)` for the difference, where `m` is the probe number. Here `δ` is
the comparison gain and `ε` bounds the remainders on a unit cylinder.

We do not require the frequencies in one band to be treated as a single term.
Instead we give individual estimates and an upper bound on the total number of
waves. To read as a complex representation split each wave in two, at `k` and
`-k`, assigned to the indicated center and its negative respectively.
Grouping by center only increases prefactors by the wave count.
-/
def BandComparison (Λ : Carriers) (silent : Bool) (κ : ℝ) (l : ℕ) (d : ℝ) (h : ℕ)
    (A P ε δ : ℝ) (X : R2) (f g : R3 → E) : Prop :=
  ∃ (ks : Finset R2) (center : R2 → ℝ) (a : Analyzer X),
    let c := a.table f
    let c' := a.table g
    (ks.card : ℝ) ≤ P ∧
    (silent = true → ∀ k ∈ ks, center k = 0) ∧
    (∀ k ∈ ks, center k ∈ Λ.sums l ∧ ‖k - !₂[center k, 0]‖ ≤ κ ^ (0.99 : ℝ)) ∧
    c.Bounds ks (Λ.probe ∘ center) d h A P ∧
    c'.Bounds ks (Λ.probe ∘ center) d h A P ∧
    WaveTable.Bounds (c - c') ks (Λ.probe ∘ center) d h (A ^ (0.96 : ℝ)) (δ * P) ∧
    DJetOn h d (fun x => f x - c.synth ks x) (cylinder X 1) ε ∧
    DJetOn h d (fun x => g x - c'.synth ks x) (cylinder X 1) ε

end

/-! ## Outputs

We ask for a response, two solutions of the physical equations and two
graph charts. `ω`: vorticity. `m`: impulse (a curl potential). `δ`:
scalar longitude correction determined by a passive equation
(cf. `Chart.lonSrc`); `θ`: inverse displacement as a function of
graph coordinates.
-/

/-- A response to the inputs. The equations and outputs below are phrased in terms
of such a response. In particular the functions being differentiated in the
first variation are independent of the chosen direction. -/
structure Dynamics where
  «ω» : Run → Fluid → Field
  m : Run → Fluid → Field
  δ : Run → Fluid → ℝ → R3 → ℝ
  θ : Run → Fluid → ℝ → R3 → ℝ

/-- Interior cutoff for the longitude source, between fractions 40% and 60%
of the chart radius (formula for `cutBall`). -/
def Param.lonMask (p : Param) (x : R3) : ℝ :=
  let inner := 40 * Real.sqrt p.κ
  let outer := 60 * Real.sqrt p.κ
  Real.smoothTransition ((outer^2 - ‖hor x - 0‖^2) / (outer^2 - inner^2))

namespace Dynamics

/-! ### Physical equations and longitude

The chamber kernel used in `induced` is the truncated Biot–Savart kernel.
`vel` is the total velocity; `b` is the difference from the reference.
-/

/-- Equation in integrated form. -/
def HasDt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (u g : ℝ → R3 → E) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∀ x, IntervalIntegrable (g · x) volume a t ∧
    u t x - u a x = ∫ s in a..t, g s x

variable (D : Dynamics)

def vel (r : Run) (f : Fluid) : Field :=
  induced r.s.L (r.ambient f) (D.ω r f)

def b (r : Run) (f : Fluid) : Field := D.vel r f - r.s.H

def lonSrc (r : Run) (f : Fluid) (t : ℝ) :=
  r.s.c.push r.s.L t (fun x => r.p.lonMask x * r.s.c.lonSrc t (r.p.nu f) (D.b r f t) x)

def vortRHS (r : Run) (f : Fluid) (t : ℝ) :=
  r.p.nu f • coordLaplacian (D.ω r f t) - lieTwo (D.vel r f t) (D.ω r f t) + curl (r.source f t)

def impulseRHS (r : Run) (f : Fluid) (t : ℝ) :=
  r.p.nu f • coordLaplacian (D.m r f t) - lieOne (D.vel r f t) (D.m r f t) + r.source f t

def lonRHS (r : Run) (f : Fluid) (t : ℝ) :=
  r.p.nu f • coordLaplacian (D.δ r f t) - advect (D.vel r f t) (D.δ r f t) + D.lonSrc r f t

/-- Actual evolutions in the local model. -/
structure Evolution (r : Run) (f : Fluid) (h : ℕ) : Prop where
  ω_reg : CxPer (h+3 : ℕ) r.s.L (D.ω r f) (r.p.I f)
  m_reg : CxPer (h+3 : ℕ) r.s.L (D.m r f) (r.p.I f)
  vel_div : ∀ t ∈ r.p.I f, coordDivergence (D.vel r f t) = 0
  curl_eq : ∀ t ∈ r.p.I f, curl (D.m r f t) = D.ω r f t
  initial : D.m r f (r.p.start f) = r.init f
  vorts : HasDt (r.p.start f) (D.ω r f) (D.vortRHS r f) (r.p.I f)
  impulse : HasDt (r.p.start f) (D.m r f) (D.impulseRHS r f) (r.p.I f)
  δ_reg : CxPer (h+3 : ℕ) r.s.L (D.δ r f) (r.p.I f)
  δ_initial : D.δ r f (r.p.start f) = 0
  passive : HasDt (r.p.start f) (D.δ r f) (D.lonRHS r f) (r.p.I f)

  vel_reg : ∀ t ∈ r.p.I f, SpatiallyPeriodic (h+3 : ℕ) r.s.L (D.vel r f t)
  source : ∀ t ∈ r.p.I f, ∀ x ∈ r.p.strip 4,
    D.lonSrc r f t (r.s.c.F t x) = r.s.c.lonSrc t (r.p.nu f) (D.b r f t) x
  graphing : ∀ t ∈ r.p.I f,
    Graphing (r.s.c.F t) (r.p.strip 4) (D.δ r f t) (D.θ r f t)

/-! ### Endpoint comparison of outputs on graph cylinders

We use total derivative order `h` (arbitrary, ≥ 12; thus covers the rectangular
order convention of Paper I by increasing the requested order). Our cylinders
have horizontal radius one; they may span the whole longitude range.

Estimates apply jointly to the observations and their derivatives
(see `Variations` below).
-/

/-- Observation at the final time, weighted as in the endpoint norm. -/
def Q (r : Run) (f : Fluid) : R3 → Obs :=
  observe r.p.Rf (r.s.c.F 1) (D.ω r f 1) (D.θ r f 1)

/-- Observation and first variation (at fixed graph coordinates). -/
def output (l : Line) (f : Fluid) (x : R3) : Obs × Obs :=
  (D.Q l.toRun f x, deriv (fun a => D.Q (l.atPar a) f x) 0)

/-- Endpoint estimates on any unit cylinder. If there are no nonzero
carriers locally on input, only the zero-centered band is needed. -/
def Endpoint (l : Line) (h : ℕ) (K : ℝ) (Λ : Carriers) (silent : R2 → Prop) : Prop :=
  ∀ X : R2, ‖X‖ ≤ 2 * Real.sqrt l.p.κ →
    ∀ quiet : Bool, (quiet = true → silent X) →
    let d := l.p.d .visc 1
    let η := l.p.endpointGain h
    (∀ f, DJetOn h d (D.output l f) (cylinder X 1) K) ∧
      DJetOn h d (D.output l .visc - D.output l .euler) (cylinder X 1) η ∧
      BandComparison Λ quiet l.p.κ l.p.length d h l.p.A K (l.p.eps 2.01) η
        X (D.output l .visc) (D.output l .euler)

end Dynamics

/-! ### Smooth moments

We normalize the three-derivative bound on the test.
-/

def MomentTest (L : ℝ) (φ : R3 → R3) : Prop :=
  IsPer L φ ∧ JetBoundOn 3 1 1 φ Set.univ 1

namespace Dynamics

variable (D : Dynamics)

def moment (r : Run) (f : Fluid) (t : ℝ) (φ : R3 → R3) : ℝ :=
  ∫ x in perBox r.s.L, dot (D.ω r f t x) (φ x)

def momentVar (l : Line) (f : Fluid) (t : ℝ) (φ : R3 → R3) : ℝ :=
  ∫ x in perBox l.s.L, dot (deriv (fun a => D.ω (l.atPar a) f t x) 0) (φ x)

/-- Bounds through first variation, and comparison with Euler after its launch. -/
structure Moments (l : Line) (K η : ℝ) : Prop where
  size (f t) (ht : t ∈ l.p.I f) (φ : R3 → R3) (hφ : MomentTest l.s.L φ) :
    |D.moment l.toRun f t φ| ≤ K / l.p.R t ^ 2 ∧
    |D.momentVar l f t φ| ≤ K / l.p.R t ^ 2
  compare (t) (ht : t ∈ l.p.I .euler) (φ : R3 → R3) (hφ : MomentTest l.s.L φ) :
    |D.moment l.toRun .visc t φ - D.moment l.toRun .euler t φ| ≤ η / l.p.R t ^ 2 ∧
    |D.momentVar l .visc t φ - D.momentVar l .euler t φ| ≤ η / l.p.R t ^ 2

/-! ### Variations -/

/-- A first variation, with uniform quadratic remainder in a spatial
jet norm. -/
structure First {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (u : ℝ → R3 → E) (S : Set R3) (A : ℝ) : Prop where
  point : ∀ x ∈ S, HasDerivAt (fun a => u a x) (deriv (fun a => u a x) 0) 0
  slice : ∀ a, |a| ≤ 1 → JetBoundOn k 1 1 (u a) S A
  remainder : ∀ a, 0 < |a| → |a| ≤ 1 →
    JetBoundOn k 1 1 (fun x => u a x - u 0 x - a • deriv (fun b => u b x) 0) S (A * a^2)

/-- First variations of vorticity in physical space and observations
in graph coordinates. In particular `momentVar` can equivalently be
computed by differentiating the moment. -/
structure Variations (l : Line) (h : ℕ) : Prop where
  vort : ∃ A, ∀ f, ∀ t ∈ l.p.I f,
    First (h+1) (fun a => D.ω (l.atPar a) f t) univ A
  observe : ∃ A, ∀ f, First (h+1) (fun a => D.Q (l.atPar a) f) (l.p.strip 3.8) A

end Dynamics

/-! ## Main result -/

/-- Conclusions of the layer theorem for one schedule. For any carrier
list we can choose the rule for launching; for every admissible request
both solutions work and we can compare them. `Pout` corresponds to a
sufficiently large post-estimate value of P in I §39; its exponent must
be set before choosing the final depth. -/
def Prepares (p : Param) (h : ℕ) (σ Pout : ℝ) (s : Schedule) : Prop :=
  ∃ D : Dynamics, ∀ Λ : Carriers, CarrierOK Λ p.κ p.P p.length →
    ∃ r : Rule, r.InitialBounds p s Λ h σ ∧
      ∀ q : Request, q.Good p s Λ h σ MeasPer →
        let l := r.line p s Λ q
        -- Both fluids through final comparison, and longitude charts:
        (∀ a ∈ Icc (-1) 1, ∀ f, D.Evolution (l.atPar a) f h) ∧
        -- Comparison of outputs, bands, and moments through one variation:
        D.Variations l h ∧
        D.Endpoint l h Pout Λ (q.silent Λ) ∧
        D.Moments l Pout p.gain

/-- Paper I, Theorem "Preparation of a vortex layer". We take
measurable time inputs; the variations are directional derivatives
along real lines. We use a direct planar initialization to reach the
unwinding stage; this is *not* the launch from packet sites of the
more elaborate preparation theorem used in the cascade.

Names in the statement:
* `h`: total order testing endpoint;
* `σ`: Gevrey order;
* `n`: parameter tending to infinity. We specify exponents on `n`
  by successive choices using `∀ᶠ` ("for all sufficiently large").
* `g`: geometry exponent; `κ`: bandwidth parameter (typical exponent `k`);
* `b`: budget exponent for inputs; `B`: budget exponent for outputs;
* `f`: exponent of final depth; `A`: amplitude exponent;
* `K`: exponent of inverse diffusion length; `K*δs`: Euler launch depth exponent;
* `m`: requested precision for motion, in diffusion-length powers.
-/
def VortexLayerTheorem : Prop :=
  ∀ h : ℕ, 12 ≤ h → ∀ σ : ℝ, 2 ≤ σ → ∀ g : ℝ, 0 < g →
  ∀ᶠ k : ℝ in atTop, ∀ b : ℝ, 2*k ≤ b →
  ∀ᶠ B : ℝ in atTop, ∀ᶠ f : ℝ in atTop,
  ∀ A : ℝ, 0 < A → ∀ δs : ℝ, 0 < δs → δs ≤ 0.0001 →
  ∀ᶠ K : ℝ in atTop, ∀ m : ℝ,
  ∀ᶠ n : ℝ in atTop, ∀ κ ∈ Icc (n ^ (k/2)) (n ^ (2*k)),
    ∃ p : Param, p.G = n ^ g ∧ p.κ = κ ∧ p.P = n ^ b ∧
      p.Rf = n ^ f ∧ p.A = n ^ (A/2) ∧ p.V = n ^ K ∧ p.S = p.V ^ δs ∧
        -- One schedule, common to the whole target class:
        ∃ s : Schedule, s.OK p p.geom (p.V ^ (-m)) ∧ s.Harmonic p.geom ∧
          Prepares p h σ (n ^ B) s

end VorticityPreparation.VortexLayer

end

end OAI.MathematicalPhysics.NavierStokes
