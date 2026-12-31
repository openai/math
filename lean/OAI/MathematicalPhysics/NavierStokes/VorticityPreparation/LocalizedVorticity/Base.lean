module

public import OAI.Analysis.AsymptoticField.Sequence
public import OAI.Analysis.IncompressibleFlow.Vorticity.PeriodicEvolution
public import OAI.Analysis.VectorCalculus.Linear
public import OAI.Analysis.DifferentialForms.SolenoidalCutoff.RadialHomotopy

/-!
# Packet definitions

Vorticity packets, units, layout, scales in a stroke; weather (viscosity and
external velocity); chamber executions and emissions. See Paper I starting
at "Equation, units and prescribed motions".
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.RightDerivative
open OAI.Analysis.DifferentialForms.SolenoidalCutoff OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.NormEstimates
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace VorticityPreparation.LocalizedVorticity

open Analysis.AsymptoticField Set _root_.MeasureTheory
open scoped FastNormed FastVector ContDiff

/-! ## Units and fields -/

/-- Parameters common to the packet computation. -/
structure Room where
  /-- Period. -/
  L : ℝ
  /-- `V⁻²` is nominal viscosity. -/
  V : ℝ

/-- Parameters of the bank being operated on. -/
structure Cell extends Room where
  /-- Cell size. -/
  h : ℝ
  /-- Memory parameter. -/
  E : ℝ
  /-- Grid parameter, sets the exponential accuracy scale. -/
  N : ℝ
  /-- Region with a higher gradient allowance for external velocities. -/
  badge : Set R3 := ∅
  /-- Switch: require a stronger sparsity bound and guarantee low emissions. -/
  lean : Bool := false

namespace Cell

def a (p : Cell) := p.E ^ (-3.05 : ℝ)
/-- Vorticity unit. -/
def unit (p : Cell) := p.a * p.h
/-- Packet support radius in cell coordinates, in the registers. -/
def regRad (p : Cell) := p.N ^ (0.1 : ℝ)
def expTail (p : Cell) (q : ℝ) := Real.exp (-(p.N ^ q))

end Cell

/-- Vector fields in cell coordinates or physical coordinates (possibly periodic).
Smooth analytic estimates use `Sol` below. -/
abbrev VF := R3 → C3

/-- Smooth and solenoidal. -/
structure Sol (f : VF) : Prop where
  smooth : ContDiff ℝ ∞ f
  div : coordDivergence f = 0

abbrev Confined (R : ℝ) (f : VF) : Prop := ∀ ⦃x : R3⦄, R < ‖x‖ → f x = 0

/-- A smooth solenoidal packet supported in a ball. -/
structure IsPacket (r : ℝ) (f : VF) : Prop extends Sol f where
  supp : Confined r f

structure WellField (L : ℝ) (f : VF) : Prop extends Sol f where
  per : IsPer L f

def RealVF (f : VF) : Prop := ∀ x, imVec ℂ (f x) = 0
def SupLe (f : VF) (A : ℝ) : Prop := ∀ x, ‖f x‖ ≤ A

/-- Pointwise sup norm. As usual useful on bounded fields, which is the content of `SupLe`. -/
def size (f : VF) : ℝ := ⨆ x, ‖f x‖
def shift (d : R3) (f : VF) : VF := fun x => f (x - d)

/-! ## Scales in a stroke

Cf. Paper I, “Equation, units and prescribed motions”. The small power allowance
`strokeTiny` is for hypotheses such as polynomial geometry bounds; it need not
dominate the other losses, such as the density budget of an array.
-/

/-- Growth at least a small power (dual to `PolyGrowth`). -/
def Grows [Scale] (a : RepresentativeSequence ℝ) : Prop := ∃ d : ℝ, 0 < d ∧ Ev i, scalePower d i ≤ a i

abbrev strokeTiny : ℝ := 0.000000001

structure StrokeSize (p : Cell) : Prop where
  h_pos : 0 < p.h
  L_pos : 0 < p.L
  E_one : 1 ≤ p.E
  V_one : 1 ≤ p.V
  V_min : p.E ^ (10000 : ℝ) ≤ p.V
  L_max : p.L ≤ p.E ^ strokeTiny
  L_min : 1 / p.L ≤ p.E ^ strokeTiny
  h_max : p.h ≤ p.V ^ (-(2 / 3) : ℝ) * p.E ^ (1 + strokeTiny)
  h_min : p.V ^ (-(2 / 3) : ℝ) * p.E ^ (1 - strokeTiny) ≤ p.h

/-- Scale regime for theorems of the form

```lean
∀ [Scale] (p : RepresentativeSequence Cell), StrokeScale p → Ev i, conclusion (p i)
```
-/
structure StrokeScale [Scale] (p : RepresentativeSequence Cell) : Prop where
  size : Ev i, StrokeSize (p i)
  large : Grows fun i => (p i).E
  poly : PolyGrowth fun i => (p i).V

/-! ## Ports and wires

We place arrays of packets, one per **port**. A wire gives their profiles and
strengths. Components in cell coordinates become periodic fields by
`Port.packet` (or `Cell.pack`); these fields with strengths added up give
`Wire.mass`. -/

structure Port where
  center : R3
  h : ℝ

def Cell.port (p : Cell) (center : R3) : Port := ⟨center, p.h⟩

def Port.raw (d : Port) (f : VF) (x : R3) := f (d.h⁻¹ • (x - d.center))

/-- Place the packet, here with strength 1. -/
def Port.packet (r : Room) (d : Port) (f : VF) : VF :=
  periodize r.L (d.raw f)

namespace Cell
variable (p : Cell)

/-- Place at center c. -/
def pack (c : R3) (f : VF) : VF :=
  (p.port c).packet p.toRoom f

def unpack (c : R3) (f : VF) : VF := fun x => f (c + p.h • x)

end Cell

structure Wire (ι : Type*) where
  /-- Components. -/
  f : ι → VF
  /-- Strengths in absolute units (e.g. ah). Ink `false` is what enters the
  chamber equation. Ink `true` is passive: it can trace a transparent signal,
  e.g., in a multiplication whose receiver has weight zero. -/
  ink : Bool → ι → ℂ

section
variable {ι : Type*}

abbrev Wire.c (w : Wire ι) := w.ink false

def Wire.packets (r : Room) (d : ι → Port) (w : Wire ι) : Wire ι :=
  ⟨fun i => (d i).packet r (w.f i), w.ink⟩

def Wire.total [Fintype ι] (w : Wire ι) : VF := ∑ i, w.c i • w.f i

def Wire.mass [Fintype ι] (r : Room) (d : ι → Port) (w : Wire ι) (b : Bool) : VF :=
  ∑ i, w.ink b i • (d i).packet r (w.f i)

/-- The passive ink need not be holomorphic. This is intentional: switching
it discontinuously is a way of testing that it has no effect (within a
holomorphic family of legal settings). -/
def Wire.Hol (w : ℂ → Wire ι) (U : Set ℂ) : Prop :=
  (∀ i x, DifferentiableOn ℂ (fun z => (w z).f i x) U) ∧
    ∀ i, DifferentiableOn ℂ (fun z => (w z).c i) U

end

/-! ## Layout for parallel arithmetic -/

section

variable (p : Cell)

/-- Snapping spacing (cells). -/
def Cell.P := 128 * p.N

/-- Site pitch (physical). -/
def Cell.pitch := p.h * p.E ^ (30 : ℝ)

/-- Integer grid spacing in cells; fine-to-site refinement by m bits. -/
structure Cell.Refinement (m : ℕ) : Prop where
  int : ∃ n : ℕ, p.N = n
  eqn : p.pitch = p.h * p.P ^ 2 * 2 ^ m

end

/-- Aligned with the sink grid and on the same phases for local translations. -/
def Snapped (h N : ℝ) (x : R3) : Prop :=
  ∀ i, ∃ k : ℤ, x i = 128 * N * h * k

/-- A well spaced array of (physical) centers. -/
structure Seated {ι : Type*} (p : Cell) (R : ℝ) [Fintype ι] (c : ι → R3) : Prop where
  inside (i) : ‖c i‖ ≤ 2 * R
  sep (i j) (hne : i ≠ j) : p.N * p.h / 20 ≤ dist (c i) (c j)
  sparse (x) : ((Finset.univ.filter fun i =>
    dist (c i) x ≤ p.h * p.E ^ 22).card : ℝ) ≤ p.N ^ 2
  card : (Fintype.card ι : ℝ) ≤ p.V ^ 4
  mass : p.lean = true → (Fintype.card ι : ℝ) * p.h ^ 3 ≤ p.E ^ (-89.997 : ℝ)

/-- Positions for a gate/data bank (e.g. groups of registers, polylog many per site).
Like Seated but tighter inside and snapped to particular sinks. -/
structure Bank (p : Cell) (R : ℝ) {α : Type*} [Fintype α] (c : α → R3) : Prop where
  inside (i) : ‖c i‖ ≤ R
  snapped (i) : Snapped p.h p.N (c i)
  seated : Seated p R c

/-! ## Weather: external inputs

To allow feedback from rough initial vorticity, our gradient charges
permit an initial transient. Also a "badge" can mark remote regions
of storage where larger gradients are needed. Off badge, speed and
gradient use the same, smaller scale.
-/

/-- Inputs from outside the chamber.
Time always global. -/
structure Env where
  w : ℝ → VF
  ν : ℝ → ℂ

def Env.ζ (e : Env) (r : Room) (t : ℝ) : ℂ := r.V ^ 2 * e.ν t - 1

def linger (τ : ℝ) : ℝ := 1 + τ ^ (-(1 / 8) : ℝ)

structure Gentle (badge : Set R3) (w g : ℝ) (I : Set ℝ) (f : ℝ → VF) : Prop where
  speed : ∀ t ∈ I, SupLe (f t) w
  grad {s t : ℝ} : s ∈ I → t ∈ I → s < t →
    ∀ x, ‖fderiv ℝ (f t) x‖ ≤ g * linger (t - s)
  far {s t : ℝ} : s ∈ I → t ∈ I → s < t →
    ∀ x, x ∉ badge → ‖fderiv ℝ (f t) x‖ ≤ w * linger (t - s)

structure Env.Regular (r : Room) (e : Env) (I : Set ℝ) : Prop where
  reg : CxRPer ∞ r.L e.w I
  div : ∀ t ∈ I, coordDivergence (e.w t) = 0
  ν : ContinuousOnR e.ν univ

structure Env.Small (r : Room) (δ : ℝ) (I : Set ℝ) (e : Env) : Prop
    extends e.Regular r I where
  viscosity : ∀ t, ‖e.ζ r t‖ ≤ δ
  w : ∀ t ∈ I, bcNorm 1 (e.w t) ≤ δ / r.V

structure Env.Charged (r : Room) (badge : Set R3) (ζ w g : ℝ) (I : Set ℝ) (e : Env) : Prop
    extends e.Regular r I, Gentle badge w g I e.w where
  viscosity : ∀ t, ‖e.ζ r t‖ ≤ ζ

def Cell.δ (p : Cell) := p.E ^ (-3.99 : ℝ)

/-- Standard weather range for arithmetic blocks.
Derivatives above order one are not quantitatively bounded. -/
abbrev Env.Allowed (p : Cell) (I : Set ℝ) (e : Env) :=
  Env.Charged p.toRoom p.badge p.δ (p.δ / p.V) (p.V ^ (-0.35 : ℝ)) I e

def Env.Hol (I : Set ℝ) (e : ℂ → Env) (U : Set ℂ) : Prop :=
  (∀ t ∈ I, ∀ x, DifferentiableOn ℂ (fun z => (e z).w t x) U) ∧
    ∀ t, DifferentiableOn ℂ (fun z => (e z).ν t) U

/-- Adjustment (e' instead of e), at fixed viscosity. -/
structure Env.Bias (r : Room) (I : Set ℝ) (e : Env) (badge : Set R3)
    (w g : ℝ) (e' : Env) : Prop extends Gentle badge w g I (e'.w - e.w) where
  regular : e'.Regular r I
  ν : e'.ν = e.ν
  base : e.Regular r I

abbrev Env.Nudge (r : Room) (I : Set ℝ) (e : Env) (δ : ℝ) (e' : Env) : Prop :=
  e.Bias r I ∅ δ δ e'

/-- Add a wind. -/
def Env.blow (e : Env) (f : ℝ → VF) : Env := ⟨e.w + f, e.ν⟩

/-- Complex line of biases. -/
def Env.line (e e' : Env) (z : ℂ) : Env := e.blow (z • (e'.w - e.w))

/-! ## Chamber

`run`, `wind`, and `probe` are quantities for *uncut* evolutions. On a
block without cuts we can use `run` (active dynamics) on a sum and `probe`
(passive dynamics in that velocity field) on its components.

On longer programs we also use **tracks**: records of active vorticity that
need not strictly follow `run` — small jumps are allowed; see `Trace`.
-/

/-- Smooth periodic vorticity transported with diffusion in velocity field `v`.
This does **not** assert hypotheses on the velocity or viscosity. -/
structure Advects (L : ℝ) (ν : ℝ → ℂ) (v w : ℝ → VF) (I : Set ℝ) : Prop where
  reg : CxPer ∞ L w I
  sol : ∀ t ∈ I, coordDivergence (w t) = 0
  pde : VorticityEquation ν v 0 w I

/-- The prescription of motions via imposed velocity.
The equation uses H only on [a,b). It will in fact be synthesized
by a smooth program. -/
structure MotionSchedule where
  a : ℝ
  b : ℝ
  H : ℝ → R3 → R3

def MotionSchedule.I (S : MotionSchedule) := Icc S.a S.b

/-- Right-open interval of a score (compare `S.I`). -/
abbrev MotionSchedule.J (S : MotionSchedule) := Ico S.a S.b

def MotionSchedule.seq (S S' : MotionSchedule) : MotionSchedule where
  a := S.a
  b := S'.b
  H t := if t < S.b then S.H t else S'.H t

/-- Concatenate at b with the right convention. -/
abbrev splice {α : Sort*} (b : ℝ) (f g : ℝ → α) :=
  fun t => if t < b then f t else g t

abbrev Track := ℝ → VF

def MotionSchedule.drift (S : MotionSchedule) (e : Env) : ℝ → VF :=
  (fun t x => ofRealVec ℂ (S.H t x)) + e.w

def Room.velocity (r : Room) (S : MotionSchedule) (e : Env) (J : Track) : ℝ → VF :=
  induced r.L (S.drift e) J

def run (r : Room) (S : MotionSchedule) (e : Env) : VF → ℝ → VF :=
  chamber r.L e.ν (S.drift e) 0 S.a

def wind (r : Room) (S : MotionSchedule) (e : Env) (F : VF) : ℝ → VF :=
  induced r.L (S.drift e) (run r S e F)

def probe (r : Room) (S : MotionSchedule) (e : Env) (F : VF) : VF → ℝ → VF :=
  vorts r.L e.ν (wind r S e F) 0 S.a

section
variable {ι κ : Type*} [Fintype ι]

/-- Evolved fields, all in physical coordinates with units suppressed. -/
def tested (r : Room) (S : MotionSchedule) (e : Env) (w : Wire ι) (i : ι) : ℝ → VF :=
  probe r S e w.total (w.f i)

/-- Read a centered profile at the port (using a solenoidal trim). -/
def Port.extract (d : Port) (R : ℝ) (f : VF) : VF :=
  trim 0 (R / 2) R (fun x => f (d.center + d.h • x))

def extractWire (r : Room) (S : MotionSchedule) (e : Env) (w : Wire ι)
    (parent : κ → ι) (d : κ → Port) (R : ℝ) : Wire κ where
  f j := (d j).extract R (tested r S e w (parent j) S.b)
  ink b j := w.ink b (parent j)

/-- Localization hypothesis: each endpoint field is tiny away from
R/2-cell neighborhoods of its destinations. -/
def GoesTo (r : Room) (fields : ι → VF)
    (parent : κ → ι) (d : κ → Port) (R ε : ℝ) : Prop :=
  ∀ i, ∀ x ∈ perBox r.L,
    (∀ j, parent j = i → (d j).h * (R / 2) ≤ dist x (d j).center) → ‖fields i x‖ ≤ ε

end

/-! ## Emissions

Through a chamber program the active vorticity is to be disclosed, with
bounds also on its velocity and weak size. Estimates uniform over all
kernels of the indicated cost are convenient for smooth-kernel proxy
fields in remote storage, etc.
-/

def WeakSize (L : ℝ) (f : VF) (w : ℝ) : Prop :=
  ∀ ⦃Y : Type⦄ [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {g : R3 → C3 →L[ℝ] Y}, IsPer L g → ContDiff ℝ 1 g →
    ∀ {M : ℝ}, (∀ x, ‖g x‖ ≤ M) → (∀ x, ‖fderiv ℝ g x‖ ≤ M) →
      ‖∫ x in perBox L, g x (f x)‖ ≤ M * w

structure Through (L A s w : ℝ) (f : VF) : Prop where
  size : SupLe f A
  speed : SupLe (biotSavart L f) s
  weak : WeakSize L f w

abbrev Cell.Thru (p : Cell) (f : VF) : Prop :=
  Through p.L (p.E ^ (-0.01 : ℝ)) (p.E ^ (-0.01 : ℝ) / p.V)
    (p.E ^ (-90.01 : ℝ) / p.V) f

end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
