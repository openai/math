module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.PolarVec
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Rotate
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Charts at the handoff

A cylinder chart (`t,x,n`) holds both the post-pulse spacetime and its long-time
Kerr evolution. `radial` is the chart change to the advanced-time chart in which
the pulses are constructed, also used at past null infinity (`x=0`, finite
advanced time). Its shifts are chosen to match the target Kerr metric through
first order in spin.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff

set_option autoImplicit false
noncomputable section

open SmoothBranching

open Kerr

/-- Twice tortoise radius at mass one. -/
def delay (x : ℝ) := 2 / x + 4 * Real.log ((1 - 2 * x) / x)

/-- Angular shift between retarded and advanced, in units of spin. -/
def turn (x : ℝ) := 2 * x + Real.log (1 - 2 * x)

/-- Numerator in the time shift slope `cap / x²`. -/
def cap (x : ℝ) := (1 + Model.blend x) / (1 - 2 * x) - Model.blend x * x ^ 2

def slope (x : ℝ) := cap x / x ^ 2

/-- Advanced time minus cylinder time. -/
def vShift (x : ℝ) := 1 - ∫ t in (1 / 2 : ℝ)..x, slope t

def rate (x : ℝ) := -Model.s 0 x - 2 * x * cap x

def twirl (x : ℝ) := ∫ t in (1 / 2 : ℝ)..x, rate t

def radial (a : V 3) (z : V 4) :=
  polar (z 0 + vShift (x z)) (x z) (rot a (twirl (x z)) (ang z))

def radInv (a : V 3) (z : V 4) :=
  polar (z 0 - vShift (x z)) (x z) (rot a (-twirl (x z)) (ang z))

lemma radial_time (a : V 3) (z : V 4) :
    radial a z 0 = z 0 + vShift (x z) := rfl

lemma radInv_time (a : V 3) (z : V 4) :
    radInv a z 0 = z 0 - vShift (x z) := rfl

variable (a : V 3) {z : V 4}

lemma x_radial (hz : x z < 2) : x (radial a z) = x z :=
  x_polar _ hz ((rad_rot ..).trans (rad_ang hz))

lemma ang_radial (hz : x z < 2) :
    ang (radial a z) = rot a (twirl (x z)) (ang z) :=
  ang_polar _ hz ((rad_rot ..).trans (rad_ang hz))

lemma x_radInv (hz : x z < 2) : x (radInv a z) = x z :=
  x_polar _ hz ((rad_rot ..).trans (rad_ang hz))

lemma ang_radInv (hz : x z < 2) :
    ang (radInv a z) = rot a (-twirl (x z)) (ang z) :=
  ang_polar _ hz ((rad_rot ..).trans (rad_ang hz))

lemma radial_radInv (hz : x z < 2) : radial a (radInv a z) = z := by
  rw [radial, radInv_time, x_radInv a hz, sub_add_cancel,
    ang_radInv a hz, ← rot_add, add_neg_cancel, rot_zero, polar_repr]

lemma radInv_radial (hz : x z < 2) : radInv a (radial a z) = z := by
  rw [radInv, radial_time, x_radial a hz, add_sub_cancel_right,
    ang_radial a hz, ← rot_add, neg_add_cancel, rot_zero, polar_repr]

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff
