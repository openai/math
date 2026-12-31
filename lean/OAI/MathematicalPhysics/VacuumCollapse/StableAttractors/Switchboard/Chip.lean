module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard.ControllerNet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Quartic.Pulse
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRCKAPI
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Analog circuit (labelled receiver and emission pulses)

Each site operates on a small beam of ports (time and angle). Emissions
are short pulses with profiles on small angular caps. Here we do without
the profiles! Instead, a device is modeled by a time-dependent bilinear
form on a fixed Banach space of angular data: given the input (phase reading)
it tells us how the emission will test against smooth angular functions.

The circuit board (`Chip`) is fixed ordinary data. Its label kernels are
extended smoothly; they'll only have to be matched near the desired ports.
The devices actually used are internal to our ultrapower, approximating
angular detectors.

For [V] I5, state-space reduction and short pulse approximation. The key result (`Solve`) is existence
of a clean solution (`Chip.Clean`, `Chip.Response`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard

set_option autoImplicit false
set_option synthInstance.maxSize 512

@[expose] public section
noncomputable section

open scoped Accelerate FastAdditive
open Set

abbrev D := X 3

/-- Node coordinates, also for ambient directions. -/
abbrev Label := ℝ × D

/-- All-orders global symbol estimates, unit prices. Include internal
smoothness (even when estimates only at all standard orders). -/
structure Smooth {X F ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Axes X ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (G : Gauge) (f : ℋ (X → F)) (r : ℋ ℝ) : Prop where
  reg : Ev (COn ⊤ f univ)
  sym (x : ℋ X) : G.Sym ⊤ f x 1 r

/-- Angular box, containing the unit sphere with margin. -/
def dome : Set D := Metric.closedBall 0 2

/-- Angular test space: C⁴ up to boundary. -/
abbrev Test := CKSpace 4 dome ℝ

def slice (f : Label → ℝ) (t : ℝ) : Test :=
  ckRep 4 (fun d => f (t, d)) dome

def eval (d : D) : Test →L[ℝ] ℝ :=
  CKSpace.eval [] d

/-- Device laws: at each time a form on (input, test function). -/
abbrev Program (I : Type) := I → Quartic.Forms Test

/-- Device inputs or offsets, by period. -/
abbrev Playback (I : Type) := ℕ → I → Label → ℝ

/-- Test the emission of one node, over the interval through t. -/
def tally {I : Type} (L : Program I) (y : Playback I)
    (n : ℕ) (i : I) (t : ℝ) (f : Label → ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..t, L i r (slice (y n i) r) (slice f r)

/-- Period, state evolution, label kernels, detector design. -/
structure Chip (U I : Type) [NormedAddCommGroup U] [NormedSpace ℝ U] where
  period : ℝ
  clock : U →L[ℝ] U
  send : I → Label → U
  hear : I → Label → U →L[ℝ] ℝ
  /-- Receiver first. Lag zero: direct kernel, extended smoothly
  even on a self-link (there, only intended at forward delays or zero).
  Positive lag: diffuse kernel. -/
  impulse : ℕ → I → I → Label × Label → ℝ
  time : I → ℝ
  detector : I → Detector
  strength : I → ℝ

namespace Chip

variable {U I : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
variable (b : Chip U I)

/-- Detector functional. -/
def sensor (i : I) : Test →L[ℝ] ℝ := (b.detector i).test eval

/-- Angular Hessian at center time. -/
def test {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (i : I)
    (f : Label → F) : F :=
  (b.detector i).test (fun d => f (b.time i, d))

/-- Angular testing at both ends. -/
def link (lag : ℕ) (i j : I) : ℝ :=
  b.test i fun x => b.test j fun z => b.impulse lag i j (x, z)

def effective (i : I) : ℝ := gain (b.link 0 i i) (b.strength i)

/-- Scalar net: lag-zero self-interaction omitted
(it enters the wiring via `effective`). -/
def collapsed [Fintype I] : Net U I I := by
  classical
  exact
    { clock := b.clock
      send := cols (fun j => b.test j (b.send j))
      hear := ContinuousLinearMap.pi (fun i => b.test i (b.hear i))
      transfer := fun lag =>
        cols (fun j i => if lag = 0 ∧ i = j then 0 else b.link lag i j) }

/-- Hypotheses on the board. In particular, success at the collapsed level. -/
structure Safe [Fintype I] : Prop where
  finite : FiniteDimensional ℝ U
  period_pos : 0 < b.period
  send (j) : Smooth ordinary (b.send j) 1
  hear (i) : Smooth ordinary (b.hear i) 1
  decay : ∃ a : ℝ, 0 < a ∧ ∀ (lag : ℋ ℕ) i j,
    Smooth ordinary (b.impulse lag i j) (Real.exp (-a * lag))
  causal {i j} : b.time i < b.time j → b.impulse 0 i j = 0
  stamp (i) : b.time i ∈ Ioo 0 b.period
  separate : Function.Injective b.time
  good (i) : (b.detector i).Good
  success : b.collapsed.Success (diagonal b.effective)

/-- Device approximation. Short pulse duration δ. In stretched time
about the node, the rescaled form must approximate a weighted rank-one form:
apply detector to each argument; multiply, including duty weight and the
strength specified by the board. Infinitesimal error in operator norm.

Strengths will be negative in our application. -/
structure Plays (K : Scale) (δ : ℋ (I → ℝ)) (L : ℋ (Program I)) : Prop where
  positive (i) : Ev (0 < δ i)
  short (i) : ∀ ε : ℝ, 0 < ε → Ev (δ i < ε)
  duration (i) : Ev (∀ t, δ i < |t - b.time i| → L i t = 0)
  smooth (i) : Smooth K.g (L i) 1
  close (i) (t : ℋ ℝ) : ∀ ε : ℝ, 0 < ε →
    Ev (‖δ i • L i t -
      (b.strength i * Quartic.duty ((t - b.time i) / δ i)) •
        (b.sensor i).smulRight (b.sensor i)‖ < ε)

variable [Fintype I]

/-- Causal equations. `dx` and `w` are offsets; `x` is the seam state;
`y` the device input, including reading offset. Integrals against emissions
are realized by the device laws. In particular:

* `a` in `step` is defined weakly via the laws.
* `reading` keeps causal ordering within a pulse by integrating only
  through reading time (even though we use kernels extended smoothly).

Here `y` is actually solved for on all ambient labels (even formally
extending time past both ends of the period). -/
structure Response (L : Program I)
    (dx : ℕ → U) (w : Playback I)
    (x : ℕ → U) (y : Playback I) : Prop where
  start : x 0 = 0
  step (n) : ∃ a : U, x (n+1) = b.clock (x n + a) + dx n ∧
    ∀ g : U →L[ℝ] ℝ, g a = ∑ i, tally L y n i b.period (g ∘ b.send i)
  reading (n i z) :
    y n i z =
      b.hear i z (x n) +
      (∑ j, tally L y n j z.1 (fun l => b.impulse 0 i j (z, l))) +
      (∑ m ∈ Finset.range n, ∑ j,
        tally L y m j b.period (fun l => b.impulse (n-m) i j (z, l))) +
      w n i z

/-- Smoothness and subpower estimates (at each standard derivative order). -/
def Clean (K : Scale) (x : ℋ (ℕ → U)) (y : ℋ (Playback I)) : Prop :=
  (∀ n : ℋ ℕ, K.Bd 0 (x n)) ∧
    ∀ (n : ℋ ℕ) (i : I), Smooth K.g (y n i) 1

end Chip

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Switchboard
