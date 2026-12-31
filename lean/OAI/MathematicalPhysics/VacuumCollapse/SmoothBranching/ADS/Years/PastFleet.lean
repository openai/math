module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years.PastRate

/-!
# Reversal parameters

For each *mission*, one degree argument (ADS §§Y degree).
The flagship mission produces a common reference; other missions
will reverse other inputs with charge adjusted.

Each degree argument takes place over
```
 (u, a, p, c) ∈ [0,1] × unit_ball
```
with a product unit ball in the variables

* `a` (normalized auxiliary knob)
* `p` (probe)
* `c` (extra knobs: compact and boost).

Some knobs can be dummy on some missions.
`u` varies the duration and then the inputs.

To single out particular parameters in estimates we often use classes:

* `Voyage` selects the mission (one argument, external).
* `Aim` or `Shot` selects the parameter (internal, resp. external).
* `Horizon` or `Span` as always selects duration (matched via `OnCourse`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra

/-- Missions and the flagship. -/
class Fleet where
  Mission : Type
  flagship : Mission

export Fleet (Mission flagship)

/-- A single mission. -/
class Voyage [Fleet] where
  target : Mission

export Voyage (target)

/-- Compact and boost variables. -/
abbrev Extra :=
  EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 6)

variable [Dial]

abbrev Knobs := Dial.V × Dial.V × Extra

abbrev Control := ℝ × Knobs

def controlSet : Set Control := Set.Icc 0 1 ×ˢ Metric.closedBall 0 1

theorem compact_controlSet : IsCompact controlSet :=
  isCompact_Icc.prod (isCompact_closedBall ..)

class Aim where
  control : Control

export Aim (control)

class Shot where
  aim [UIdx] : Aim

attribute [instance_reducible, instance] Shot.aim

variable [Request] [Design]

section
variable [Moment] [Tempo]

def duration (w : Control) : ℝ :=
  10 * L + min 1 (2 * w.1) * (fullT - 10 * L)

theorem duration_start (k : Knobs) : duration (0, k) = 10 * L := by
  simp [duration]

theorem duration_full {w : Control} (h : 1 / 2 ≤ w.1) : duration w = fullT := by
  rw [duration, min_eq_left (by linarith only [h]), one_mul]
  exact add_sub_cancel ..

theorem duration_bounds {w : Control} (hw : w ∈ controlSet) (h : 10 * L ≤ fullT) :
    10 * L ≤ duration w ∧ duration w ≤ fullT := by
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg
      (le_min zero_le_one (mul_nonneg zero_le_two hw.1.1))
      (sub_nonneg.mpr h))
  · have hi := mul_le_of_le_one_left (sub_nonneg.mpr h) (min_le_left 1 (2 * w.1))
    unfold duration
    linarith only [hi]

theorem duration_cont : Continuous duration :=
  continuous_const.add ((continuous_const.min (continuous_const.mul continuous_fst)).mul
    continuous_const)

variable [Aim] [Horizon]

def OnCourse : Prop := control ∈ controlSet ∧ tT = duration control

theorem OnCourse.timeOK (hc : OnCourse) (h : 10 * L ≤ fullT) : TimeOK := by
  rw [TimeOK, hc.2]
  exact duration_bounds hc.1 h

end

variable [Scene] [Pace]

class GoodShot [Shot] [Span] : Prop where
  course : Ev OnCourse

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Years
