module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Panels
import Mathlib.Data.Nat.Choose.Multinomial
import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation

/-!
# Using the panel wind as its own proxy

The reflection of a calibration uses only the panel wind at its code
`c`. Two properties suffice. It must be an admissible wind for the
model, and it must qualify as a proxy for itself at arbitrarily high
polynomial accuracy. `PanelTest.baseRun` applies the model bounds to
an impulse in this wind. The full family `PanelAir` supplies the two
properties for every code.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section
namespace PressureFeedback.LocalControl.Cal

open StableCascade
open Analysis.AsymptoticField ChamberPackets PressureFeedback Set
open ReturnCalibration Coupon
open VX (Field)
open scoped ContDiff

/-- Ingredients available independently of calibration alignment. -/
structure BaseRun [Params] {u : Index} (R : Rig u) (π : R3 → R3) (h m : Field) : Prop where
  reference : ChamberPersistence.Reference R.s R.c R.f
  models : ChamberPersistence.Models R.s R.c R.f
  regular : CxRPer ∞ R.s.L h R.s.I
  played : ChamberPersistence.Played R.c R.f π h m
  bounds : ChamberPersistence.Controlled R.c R.f π m

variable [p : Params]
wvariable Awake

/-- A sequence of initial one-forms, written as vector fields. -/
abbrev Launch := RepresentativeSequence (R3 → R3)

/-- Support and bounds on the initial one-form and its curl, along the ultrafilter. -/
abbrev Impulse (π : Launch) := Ev i, ChamberPersistence.Impulse (rig i).c (π i)

/-- The physical panel winds associated to the asymptotic calibration. -/
abbrev wind (c) := (air c).per

/-- The rig model at index `i` with this wind and impulse. -/
abbrev model (c : Code) (π : Launch) (i : ℕ) :=
  ChamberPersistence.model (rig i).c (rig i).f (π i) (wind c i)

/-- Wind hypotheses for the reflection of one calibration. At code `c`,
the panel wind passes the model test and can serve as its own proxy at
every admissible accuracy. -/
class PanelTest (c : Code) : Prop where
  tested : Ev i, ChamberPersistence.TestWind (index i).bank (rig i).s (wind c i)
  reusable : Ev i, (rig i).Reusable (wind c i)

instance [PanelAir] (c) : PanelTest c where
  tested := (PanelAir.breeze c).mono fun _ h => h.1.2.model
  reusable := (PanelAir.breeze c).mono fun _ h => h.2

omit [Awake] in
/-- A panel wind is a proxy for itself at every sufficiently high polynomial accuracy. -/
theorem PanelTest.proxy_self (c) [PanelTest c] {a} (ha : p.B 998 ≤ a) :
    Ev i, ChamberPersistence.Proxy (index i).bank (rig i).s (wind c i)
      (scalePower a i) (wind c i) := by
  have q := rapid_iff_le_scalePower.mp (PhysicalCascade.rapid_exp_neg (p.B_pos 700)) (-a)
  filter_upwards [PanelTest.reusable (c := c), q] with i h hi
  refine h _ ⟨scalePower_mono ha i, ?_⟩
  rw [ExactCash.x, Rat.cast_one, mul_one]
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, scalePower_neg] at hi
  exact (inv_le_inv₀ (Real.exp_pos _) (scalePower_pos ..)).mp hi

/-- With an admissible impulse and a panel wind passing the test, the inviscid model
obeys the base run bounds. -/
theorem PanelTest.baseRun (c) [PanelTest c] {π} (hπ : Impulse π) :
    Ev i, BaseRun (rig i) (π i) (wind c i) (model c π i) := by
  filter_upwards [Awake.persistent, hπ, PanelTest.tested (c := c), PanelTest.proxy_self c le_rfl]
    with _ h hj hw r
  exact ⟨h.reference, h.models, r.regular, h.models.plays hj hw, h.models.controls hj hw⟩

end PressureFeedback.LocalControl.Cal

end

end OAI.MathematicalPhysics.NavierStokes
