module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastFleet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.Score

/-!
# Reversal bootstrap and degree

Contracts for the degree argument (ADS ydegree).
Data:

* `Vessel`: partial family of classical solutions
* `Bench`: scores on microlocal quantities and normalized unstable terminal reading

External bootstrap status classes:

* `Afloat`: in the domain
* `Primed` extends Afloat: classical score
* `Loaded` extends Primed: u and x envelopes
* `Sharp` extends Loaded: front approximation

(Each score ≤ 1.) Independently:

* `Sealed`: leakage negligible to every standard power
* `AtZero`: terminal reading zero
* `AtStart`: at the short-duration starting face of the degree argument

Normally use with:

* `[Voyage] [Shot] [Span] [GoodSpan] [GoodShot]` (a trajectory)
* and `[Request] [Design] [Scene] [Pace] [Dial] [Fleet] [Vessel] [Bench]`.

At `[Sharp] [Sealed] [AtZero]` each score is recovered with strict inequality.
Leakage needs some care: it too has a score, with a very low threshold.
We ask to improve its inequality when only bootstrapping leakage
with a standard (sufficiently large) power; then the other improvements
only need to be proved in the `Sealed` case, thanks to underspill.

Output contract `Reversal`: for each mission, a primed trajectory
at the desired end face, with control parameters as specified below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra Filter
open scoped FastInstances FastInstances.Normed

variable [Dial] [Fleet]

/-! ### Data -/

/-- Solution family and its domain, parameterized by `Control`, for each mission. -/
class Vessel where
  afloatAt [Voyage] [UIdx] (w : Control) : Prop
  phVAt [Voyage] [UIdx] (w : Control) : ESU → Action.State

export Vessel (afloatAt phVAt)

/-- Microlocal scores and terminal reading. -/
class Bench where
  uScoreAt [Voyage] [UIdx] (w : Control) : ℝ
  xScoreAt [Voyage] [UIdx] (w : Control) : ℝ
  approxScoreAt [Voyage] [UIdx] (w : Control) : ℝ
  leakScoreAt [Voyage] [UIdx] (w : Control) : ℝ
  readingAt [Voyage] [UIdx] (w : Control) : Dial.V

export Bench (uScoreAt xScoreAt approxScoreAt leakScoreAt readingAt)

variable [Vessel] [Bench]

section
variable [Voyage] [UIdx]

def wet : Set Control := {w | w ∈ controlSet ∧ afloatAt w}

variable [Aim]

def afloat : Prop := afloatAt control
def phV : ESU → Action.State := phVAt control
def uScore : ℝ := uScoreAt control
def xScore : ℝ := xScoreAt control
def approxScore : ℝ := approxScoreAt control
def leakScore : ℝ := leakScoreAt control
def reading : Dial.V := readingAt control

end

variable [Request] [Design]

section
variable [Moment] [Tempo]

/-- Canonical duration for a given control. -/
@[instance_reducible]
def leg (w : Control) : Horizon := ⟨duration w⟩

def classicalScoreAt [Voyage] [UIdx] (w : Control) : ℝ :=
  letI := leg w
  Escape.score (phVAt w)

variable [hz : Horizon] [Aim]

omit [Fleet] [Vessel] [Bench] in
theorem OnCourse.leg_eq (h : OnCourse) : leg control = hz :=
  congrArg Horizon.mk h.2.symm

omit [Bench] in
theorem OnCourse.classical_eq [Voyage] [UIdx] (h : OnCourse) :
    classicalScoreAt control = Escape.score phV := by
  rw [classicalScoreAt, h.leg_eq]
  rfl

end

variable [Scene] [Pace]

/-! ### Trajectory status -/

section
variable [Voyage] [Shot] [Span]

class Afloat : Prop where
  ev : Ev afloat

class Primed : Prop extends Afloat where
  classical : Ev (Escape.score phV ≤ 1)

class Loaded : Prop extends Primed where
  u : Ev (uScore ≤ 1)
  x : Ev (xScore ≤ 1)

class Sharp : Prop extends Loaded where
  approx : Ev (approxScore ≤ 1)

class Sealed : Prop where
  leak (F : ℕ) : Ev (leakScore ≤ m ^ F)

class AtZero : Prop where
  ev : Ev (reading = 0)

class AtStart : Prop where
  ev : Ev (control.1 = 0)

omit [Bench] in
theorem wet_control [GoodShot] [Afloat] : Ev (control ∈ wet) := by
  filter_upwards [GoodShot.course, Afloat.ev] with i h ha
  exact ⟨h.1, ha⟩

end

/-! ### Input contracts -/

/-- Classical domain, continuation and short-start properties. -/
class VesselOK : Prop where
  wetOpen [Voyage] : Ev (IsOpen {w : controlSet | (w : Control) ∈ wet})
  compact [Voyage] : Ev (IsCompact {w | w ∈ wet ∧ classicalScoreAt w ≤ 1})
  cont [Voyage] :
    Ev (∀ v : List (Fin 4),
      ContinuousOn (fun p : Control × ESU => Ederivs v (phVAt p.1) p.2)
        {p | letI := leg p.1; p.1 ∈ wet ∧ p.2 ∈ iSlab history})
  start [Voyage] : Ev (∀ w ∈ controlSet, w.1 = 0 → afloatAt w)
  short [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [AtStart] (j : ℕ) :
    ∃ r : ℝ, Ev (∀ v : List (Fin 4), v.length ≤ j →
      ∀ p ∈ iSlab history, ‖Ederivs v phV p‖ ≤ m * M ^ r)

section
variable [Voyage] [Shot] [Span] [GoodShot]

omit [Bench] in
theorem phV_cont [VesselOK] [Afloat] :
    Ev (∀ v : List (Fin 4), ContinuousOn (Ederivs v phV) (iSlab history)) := by
  filter_upwards [VesselOK.cont, wet_control, GoodShot.course] with i h hw hc
  intro v
  refine (h v).comp' ((continuous_const.prodMk continuous_id).continuousOn) ?_
  intro p hp
  change letI := leg control; control ∈ wet ∧ p ∈ iSlab history
  rw [hc.leg_eq]
  exact ⟨hw, hp⟩

end

class RestorePhysical : Prop where
  improve [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Sharp] [Sealed] [AtZero] :
    Ev (Escape.score phV < 1)

class RestoreU : Prop where
  improve [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Sharp] [Sealed] [AtZero] :
    Ev (uScore < 1)

class RestoreX : Prop where
  improve [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Sharp] [Sealed] [AtZero] :
    Ev (xScore < 1)

class RestoreApprox : Prop where
  improve [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Sharp] [Sealed] [AtZero] :
    Ev (approxScore < 1)
  short [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Loaded] [Sealed] [AtStart] :
    Ev (approxScore < 1)

class RestoreLeak : Prop where
  improve [Voyage] :
    ∀ᶠ F : ℕ in atTop,
      ∀ [Shot] [Span] [GoodSpan] [GoodShot] [Sharp] [AtZero],
        Ev (leakScore ≤ m ^ F) → Ev (leakScore < m ^ F)

/-- Calibration and exclusion of parameter faces. -/
class ReadingOK : Prop where
  short [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Sharp] [Sealed] [AtStart] :
    Ev (‖reading - control.2.1‖ < 1)
  knob [Voyage] [Shot] [Span] [GoodSpan] [GoodShot] [Sharp] [Sealed] [AtZero] :
    Ev (‖control.2.1‖ < 1)
  cap [Voyage] : target = flagship →
    ∃ key : Hy (Dial.V →L[ℝ] Dial.V), Ev (Function.Injective fun a => key a) ∧
      ∀ [Shot] [Span] [GoodSpan] [GoodShot] [Sharp] [Sealed] [AtZero],
        Ev (control.1 = 1) → Ev (control.2.2.2 = 0) →
          Ev (‖control.2.2.1 + key control.2.1‖ < 1)

/-! ### Output -/

def knobBox : Set Knobs := Metric.closedBall 0 1

/-- Recovery at the final face with

* knob zero and extras zero (for the flagship), or
* probe zero and a specified extra response zero.

We only require classical control of the output trajectory. -/
class Reversal : Prop where
  reverseFlag [Voyage] : target = flagship →
    ∃ (_shot : Shot) (_span : Span),
      GoodSpan ∧ GoodShot ∧ Primed ∧
        Ev (control.1 = 1 ∧ control.2.1 = 0 ∧ control.2.2.2 = 0)
  reverseAD [Voyage] : target ≠ flagship →
    ∀ row : Hy (Knobs → Extra),
      Ev (ContinuousOn row knobBox ∧ ∀ k ∈ knobBox, ‖row k - k.2.2‖ < 1) →
      ∃ (_shot : Shot) (_span : Span),
        GoodSpan ∧ GoodShot ∧ Primed ∧
          Ev (control.1 = 1 ∧ control.2.2.1 = 0 ∧ row control.2 = 0)

export Reversal (reverseFlag reverseAD)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years
