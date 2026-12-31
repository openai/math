module
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroForecast -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Margin.MacroMargin
meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Region.FourthMacroParams
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonScales

/-!
# Clocks for short seams

Choices **before** running ERun:

* a positive clearance margin deletion from the edge of the work region;
* a `Scope` scale S, covering geometry losses;
* a required pose gap η from ruling lines;
* a step width d. Steps use durations between d/2 and 1.5d.

All those have order-zero magnitude (subpower upper and lower bounds).
Also defines the step-reach tolerance and spill gain; see `Run.Step`, `Run.Spec`.
For installation and background see `ClockAPI`, `Time`.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth

set_option autoImplicit false

open Ep (K)

/-- S provides macro geometry at points with clearance δ/2. Opaque specification;
users obtain such scales by `exists_scope`, and project its properties as needed. -/
def Scope [Epoch] (R : Region) (δ : ℋ ℝ) (S : Scale) : Prop := /-impl-/
  Forecast R δ S

/-- Geometric loss function for a Broad update (`Path.Step`). Argument (`η` here)
is a lower bound in (0,1] on angle (distance of directions) at update input,
_not_ necessarily the clock's pose-gap parameter. Value bounds the reciprocal
angle at output and the frequency ratio both ways.
Importantly, this function is fixed as soon as we have S. -/
@[expose] def grazing [Cur] (S : Scale) (η : ℝ) : ℝ :=
  S.val * (1 + η⁻¹) ^ 100

@[expose] section
open scoped Price

structure Clock where
  δ : ℋ ℝ
  S : Scale
  η : ℋ ℝ
  D : Scale

namespace Clock

/-- Nominal step width. -/
def d [Cur] (c : Clock) : ℝ := c.D.val⁻¹

structure Good [Epoch] (c : Clock) (R : Region) : Prop where
  scope : Scope R c.δ c.S
  gap : Margin c.η
  domS : c.D.Bd 0 c.S.val
  gapInv : c.D.Bd 0 c.η⁻¹
  domLog : c.D.Bd 0 (Real.log K.val)
  sub : K.Bd 0 c.D.val

end Clock

variable [Epoch]

/-- Tolerance in each step-reach test. -/
def fuzz [Cur] : ℝ := Ep.shutter ^ (0.01 : ℝ)

/-- Spill gain exponent (relative to K). -/
@[price_unfold] def spillGain : ℝ := Ep.a * Epoch.tiny 140000000

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth
