module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ShortWave.FourthPathShortDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochParams
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotFine
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Very short retarded emission (Slice + Screen): conventions

Work on the aligned patch around the print vertex at time 0. `Patch` is the full
domain (needed for the ray constructions). `Slab` additionally restricts time;
spatial support is always strictly interior there, for the retarded fields.
Wave LHS operator `P` as in `ShortWave`. We use energy uniqueness only on
`Slab`.

The conormal source is an oscillatory integral over a short range in the screen
normal frequency, swept through characteristicity. Our representatives are
*internal*. Bounds, support and equations are pointwise and in powers (except
where `Ev` specifies an exact eventual property).

Here and throughout Ret we use **growth** exponents for estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Ret

set_option autoImplicit false

@[expose] public section
noncomputable section

open Wave ShortWave
open scoped Accelerate FastAdditive
open Ep (K l)

variable [Epoch]

/-- Print patch radius exponent, also for local parameters. -/
def Small {E : Type} [SeminormedAddCommGroup E] (x : ℋ E) : Prop :=
  K.Bd (-0.8 * l) x

abbrev Patch (x : ℋ (X 4)) := Small x

def Slab (x : ℋ (X 4)) : Prop :=
  Patch x ∧ K.Bd (-l) (x 0)

/-- After all the spots. -/
def Out (x : ℋ (X 4)) : Prop :=
  Patch x ∧ K.Bd (-2 * l) (x 0)

def flight [Cur] : ℝ := K.val ^ (-l)

/-- Spatially compact within the slab, and negligible in the past. -/
def Compact {E : Type} [SeminormedAddCommGroup E] (u : ℋ (X 4 → E)) : Prop :=
  ∀ x : ℋ (X 4), Slab x → ¬K.Negl (u x) → K.Bd (-l) x ∧ Ev (-2 * flight < x 0)

/-- Symbol bound on the slab: growth exponent `b`, derivative cost (cap) `c`.
In particular, the representative has regularity to each fixed order. -/
def Priced {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c b : ℝ) (u : ℋ (X 4 → E)) : Prop :=
  ∀ x : ℋ (X 4), Slab x → K.Sym c b u x

variable {ι : Type} [Fintype ι]

/-- Short retarded solution, with frequency cap `c`. -/
structure Sol (c : ℝ) (p : ℋ (LinearEq ι)) (f u : ℋ (ShortWave.Field ι)) : Prop where
  comp : Compact u
  reg : ∃ b, Priced c b u
  wave : ∀ x : ℋ (X 4), Slab x → K.Negl (P p u x - f x)

/-- Regularity at a point, with a free first derivative. -/
def Gentle {E F α : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E α]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℋ (E → F)) (x : ℋ E) : Prop :=
  K.Sym l 0 f x ∧ ∀ i : α, K.Sym l 0 (pd i f) x

/-- Operators on the patch, with principal coefficients regular and lower terms
subpower with slope at most the flight exponent. -/
structure Good (p : ℋ (LinearEq ι)) : Prop where
  sym (x : ℋ (X 4)) (hx : Patch x) : K.Sym l 0 p x
  principal (x : ℋ (X 4)) (hx : Patch x) : Gentle p.prin x
  hyp (x : ℋ (X 4)) (hx : Patch x) : Ev ((p x).p.Good)
  lower (x : ℋ (X 4)) (hx : Patch x) (ξ : ℋ (X 3)) (hξ : K.Lo 0 ξ) :
    K.Lo 0 ((p x).p.quad ξ)

/-! ## Conormal data -/

/-- The nominal phase is an outgoing optical phase. Ray parameterization uses
the value of the screen function `s`, increasing to the future along these rays.
`center` is a localization center at a spot.

Frequency is `L`; we use literal integration in a frequency variable η, normalized
so the residual phase is `L η s`. -/
structure Front where
  center : X 4
  L : ℝ
  q : X 4 → WP
  phase : X 4 → ℝ
  s : X 4 → ℝ
  ray : X 4 × ℝ → X 4

def grad (f : X 4 → ℝ) (x : X 4) : X 4 := fun i => pd i f x

namespace Front

variable (g : Front)

def screen (x : X 4) : X 4 := g.ray (x, 0)

def b (x : X 4) : ℝ :=
  2 * (g.q x).ell.bil (grad g.phase x) (grad g.s x)

def divisor (x : X 4) (η : ℝ) : ℝ :=
  g.b x + η * (g.q x).ell.bil (grad g.s x) (grad g.s x)

def velocity (x : X 4) : X 4 :=
  (2 / g.b x) • (g.q x).ell.mv (grad g.phase x)

end Front

def expi (t : ℝ) : ℂ := Complex.exp (Complex.I * t)

/-- Conditions for the scale, geometry and operator to use conormal launching.
The frequency exponent is `e`, and the amplitudes have derivative slope `d`. The
actual operator can have a very small perturbation in principal coefficients. -/
structure Setup (e d : ℝ) (p : ℋ (LinearEq ι)) (g : ℋ Front) : Prop extends Good p where
  slow : 100 * l ≤ d
  fast : 100 * d ≤ e
  cap : e ≤ 0.01
  freq : K.Mag e g.L
  pos : Ev (0 < g.L)
  center : K.Bd (-l) g.center
  time : Ev (g.center 0 ∈ Set.Icc (-1.5 * flight) (-0.1 * flight))
  screen : K.Bd (-2 * l) (g.s g.center)
  qreg (x : ℋ (X 4)) (hx : Patch x) : Gentle g.q x
  close (x : ℋ (X 4)) (hx : Patch x) : K.Bd (-0.1) ((p x).p - g.q x)
  sreg (x : ℋ (X 4)) (hx : Patch x) : Gentle g.s x
  phase (x : ℋ (X 4)) (hx : Patch x) :
    Gentle g.phase x ∧ Gentle (grad g.phase) x
  eik (x : ℋ (X 4)) (hx : Patch x) :
    K.Negl ((g.q x).ell.bil (grad g.phase x) (grad g.phase x))
  root (x : ℋ (X 4)) (hx : Patch x) (η : ℋ ℝ) (hη : Ev (|η| ≤ 10)) :
    K.Lo 0 (g.divisor x η)
  velocity (x : ℋ (X 4)) (hx : Patch x) :
    Ev (0 < g.velocity x 0) ∧ K.Lo 0 (g.velocity x 0)
  ray (x : ℋ (X 4)) (hx : Patch x) (a : ℋ ℝ) (ha : Small a) :
    Patch (g.ray (x, a)) ∧ Gentle g.ray (x, a)
  ray_s (x : ℋ (X 4)) (hx : Patch x) (a : ℋ ℝ) (ha : Small a) :
    K.Negl (g.s (g.ray (x, a)) - a)
  ray_vel (x : ℋ (X 4)) (hx : Patch x) (a : ℋ ℝ) (ha : Small a) :
    K.Negl (pd (Sum.inr ()) g.ray (x, a) - g.velocity (g.ray (x, a)))
  ray_self (x : ℋ (X 4)) (hx : Patch x) :
    K.Negl (g.ray (x, g.s x) - x)
  ray_comp (x : ℋ (X 4)) (hx : Patch x)
      (a : ℋ ℝ) (ha : Small a) (b : ℋ ℝ) (hb : Small b) :
    K.Negl (g.ray (g.ray (x, a), b) - g.ray (x, b))

/-- Frequency window for representatives, with room past integration endpoints. -/
def Freq (η : ℋ ℝ) : Prop := ∃ b : ℝ, b < 9 ∧ Ev (|η| ≤ b)

variable {E : Type} [NormedAddCommGroup E]

/-- Density bound of price (growth) `b`, supported near the source center.
Only needed for `|η| < 9` (margin to the endpoints). -/
structure Density [NormedSpace ℝ E] (d b : ℝ) (g : ℋ Front)
    (F : ℋ (X 4 × ℝ → E)) : Prop where
  sym (x : ℋ (X 4)) (hx : Patch x) (η : ℋ ℝ) (hη : Freq η) :
    K.Sym d b F (x, η)
  support (x : ℋ (X 4)) (hx : Patch x) (η : ℋ ℝ) (hη : Freq η)
      (hf : ¬K.Negl (F (x, η))) :
    K.Bd (-2 * l) (x - g.center) ∧ Ev (|η| ≤ 5)

/-- Complex exponential putting back the main phase. -/
def oscillation (g : Front) (x : X 4) : ℂ := expi (g.L * g.phase x)

section

variable [NormedSpace ℂ E]

/-- Stripped amplitude. -/
def demod (g : Front) (u : X 4 → E) (x : X 4) : E :=
  expi (- (g.L * g.phase x)) • u x

/-- Conormal source formed from a density. -/
def osc (g : Front) (F : X 4 × ℝ → E) (x : X 4) : E :=
  oscillation g x • ∫ η in (-6 : ℝ)..6, expi (g.L * η * g.s x) • F (x, η)

/-- Normalization for the source generating an outgoing amplitude of order zero. -/
def forcing (g : Front) (F : X 4 × ℝ → E) (x : X 4) : E :=
  ((g.L ^ 2 : ℝ) : ℂ) • osc g F x

/-- Leading transfer at the screen; includes the jump factor 2π. -/
def lead (g : Front) (F : X 4 × ℝ → E) (x : X 4) : E :=
  let y := g.screen x
  ((2 * Real.pi) / (Complex.I * g.b y)) • F (y, 0)

end

abbrev WaveField (ι : Type) := ShortWave.Field ι
abbrev WaveDensity (ι : Type) := X 4 × ℝ → ι → ℂ

/-! ## Variation -/

/-- Source for the variation of a retarded wave `u`, when the density and wave
operator vary but the phase, frequency and screen parameterization stay fixed. -/
def varSource (dp : LinearEq ι) (g : Front) (dF : WaveDensity ι) (u : WaveField ι) :
    WaveField ι := fun x => forcing g dF x + (dp x).acc u x

/-- Matrix of the varied wave operator's principal coefficients. -/
def varied (dp : WP) : Mat 4 := dp.ell - (0 : WP).ell

/-- Eikonal-phase discrepancy over a segment with source on the screen:
phase variation at screen when fixed at endpoint. -/
def discrepancy (dp : X 4 → WP) (g : Front) (x : X 4) : ℝ :=
  g.L * ∫ a in (0 : ℝ)..g.s x,
    let y := g.ray (x, a)
    (varied (dp y)).bil (grad g.phase y) (grad g.phase y) / g.b y

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Ret
