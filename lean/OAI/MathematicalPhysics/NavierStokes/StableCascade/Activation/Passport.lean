module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Script
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.Balance
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Activation.Chronicle
import OAI.Analysis.AsymptoticField.Ultrametric

/-!
# Passport for chamber restart

Puts together

* the wake reading at cue z,
* proximity to the reference climate,
* the grade of accuracy needed.

E.g., the finer grade is used when testing an aperture mismatch
at the ideal ignition and coupon. For running in feedback, the
trial grade is useful. See IV §GI, §RC.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.Activation
open Analysis.AsymptoticField RegularStages ReturnCalibration
open scoped FastCol FastVector

variable [Scale] [p : Params]

/-- The wind pair (through preparation, high thereafter)
to serve as reference. -/
class Nominal where
  low : AmbientField.Low.X
  high : AmbientField.High.X

/-- Two points on a rate schedule. A grade specifies both
an input tolerance and the rate ("voucher") to request from
the sharp solver. Smaller index in these parameters means
better precision. -/
inductive Grade
  | ideal
  | trial

@[reducible] def Grade.tolerance : Grade → ℚ
  | .ideal => 968
  | .trial => 971.1

@[reducible] def Grade.voucher : Grade → ℚ
  | .ideal => 968.5
  | .trial => 971.2

abbrev lowLimit := Real.exp (- Expo.visc - 3.9 * Expo.memOrd)

/-- Price ball preserving admissibility; also an inner metering ball. -/
abbrev headroom := Real.exp (-(Expo.visc * p.B 927))

section

variable [Nominal]

/-- Pass constraints on environmental inputs:
the two winds, relative viscosity (not including the rate
factor), and rate perturbation. -/
structure Climate (g : Grade) (w : AmbientField.WEnv.X) : Prop where
  low : ‖w.1.1 - Nominal.low‖ ≤ lowLimit
  high : ‖w.1.2 - Nominal.high‖ ≤ error g.tolerance
  viscosity : ‖w.2.1 - 1‖ ≤ vt (-0.0012)
  rate : ‖w.2.2‖ ≤ error g.tolerance

variable [Screens]

abbrev FeedIn : VS := Wake ×ₚ AmbientField.WEnv

variable [Width] [Script] [Coupon] [Coins]

/-- Authorization for a model run. The wake has a reading
and that reading is close to the ideal; the environment
is close to nominal. -/
structure Pass (g : Grade) (z : Cue) (x : FeedIn.X) : Prop where
  cue : ‖z - Coins.ideal‖ ≤ error g.tolerance
  awake : Awake z x.1
  climate : Climate g x.2

/-- Small changes of sharp input preserve pass,
with all slots (including cue) unchanged except actual feed. -/
lemma Pass.near [Separated p] {g z a b} (h : Pass g z a) (k : ‖b - a‖ ≤ headroom) :
    Pass g z b := by
  obtain ⟨hw, k⟩ := max_le_iff.mp k
  obtain ⟨k₁, k₂⟩ := max_le_iff.mp k
  obtain ⟨hl, hh⟩ := max_le_iff.mp k₁
  obtain ⟨hv, hr⟩ := max_le_iff.mp k₂
  have ht : headroom ≤ error g.tolerance := by cases g <;> trop []
  refine ⟨h.cue, h.awake.rewake (hw.trans (by trop [])), ?_⟩
  exact {
    low := um_trans (hl.trans (by trop [])) h.climate.low
    high := um_trans (hh.trans ht) h.climate.high
    viscosity := um_trans (hv.trans (by trop [])) h.climate.viscosity
    rate := um_pass (hr.trans ht) h.climate.rate }

variable [Engine]

/-- Model gate specification. -/
class Passport : Prop where
  gate (x) : Engine.run.Ok x ↔ ∃ g z, Pass g z x

lemma Pass.ok [Passport] {g z x} (h : Pass g z x) : Engine.run.Ok x :=
  (Passport.gate x).mpr ⟨_, _, h⟩

end

open PhysicalCascade Main Set

/-!
## Sharp test for Main activation

A dotted pass is good for reading the activation chronicle.
For the much sharper readout ("unit call") we also use

* a meter on the variation, with history weights (and a writing test);
* for late readings, an optional proxy ambient supplied in the call.

Besides its own regularity and price, the proxy need only agree
well through a time primitive. See `Exposure`.
-/

open scoped ContDiff

/-- Raw comparison rate through late readings. -/
abbrev Grade.reserve (g : Grade) := vpow (p.S g.voucher)

/-- Corresponding accuracy through the deep layer. -/
abbrev Grade.precision (g : Grade) := vpow (-p.S (g.voucher - 0.01))

/-- Meter rate through the graph switch (sharp norm). -/
abbrev earlyLimit := tier 859 * Real.exp (- Expo.visc - Expo.memOrd)

/-- Proxy wind conditions against the high ambient tape.
No need to match its point value at expiration. -/
structure Draft [Downbeat] (g : Grade) (i : ℕ) (d : AmbientField.Raw.High i)
    (h : R.Movie) : Prop where
  reg : CxRPer ∞ (AmbientField.P i) h (R.rest i)
  price : ∀ t ∈ R.rest i, ∀ x, ‖h t x‖ ≤ big 955 i
  prim : ∀ t ∈ R.rest i,
    bcNorm 1 (fun x => ∫ u in Downbeat.stop i..t, d u x - h u x) ≤
      (g.reserve i ^ 1000)⁻¹

variable [Tests.Cuts]

open Tests

/-- In the light case the low dot ambient after switch
is especially small; thus no tangent ambient needed
for the Euler comparison in the deep layer. -/
def Light (l : AmbientField.Low.X) : Prop :=
  ∀ t ∈ Ioo tg ti, ‖l t‖ ≤ vt (-0.0001)

/-- Direction limits through both parts of Main chamber.
The speed variation is especially small. The graph limit
is inverse-depth to exponent 1.3 up to budget. -/
structure Tickles [Weight] [Width] [Screens] [Script] (v : Cue)
    (d : FeedIn.X) : Prop where
  cue : ‖v‖ ≤ 1
  wake : Dose v d.1
  early : ∀ t ∈ Icc 0.18 tg, ‖d.2.1.1 t‖ ≤ earlyLimit
  graph : ∀ t ∈ Ioo tg ti, R13 t * ‖d.2.1.1 t‖ ≤ tier 859
  high : ‖d.2.1.2‖ ≤ tier 859
  viscosity : ‖d.2.2.1‖ ≤ vt (-0.0011)
  rate : ‖d.2.2.2‖ ≤ headroom

end StableCascade.Activation

end

end OAI.MathematicalPhysics.NavierStokes
