module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.NominalLaunch.Input
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.IntroTransferDefinition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Calendar
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.ExteriorEstimatesForOneMatchedSlot
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Downbeat
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schedule

/-!
# Regular port delivery

Interfaces to identify the regular field with our commissioned rule
(including gap command); to compare in Main with the ideal; and for
guard-band certification of the input pulses (`MainVest`, `SShield`).
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Trajectory
open OAI.Analysis.Harmonic.SolidHarmonic OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.NominalLaunch

open Analysis.AsymptoticField StableCascade Transfer TwoRegionControl BufferedCylinder Set VJet
open scoped FastCol

variable [Scale] [p : Params]

/-- The rule in the matched slot. -/
class RegularLink [Capacity] [Early] [Nominal] [Commission] [Event] : Prop where
  issued : Performance (Commission.rule.respond Event.wind Event.anchor) plans
  command : ∀ t, t ≤ tBack →
    regular t = TwoRegionControl.command (Commission.rule.respond Event.wind Event.anchor) t
  gap : ∀ t ∈ Set.Icc tGap tLoad, regular t = VJet.ceval (Early.base.gap t)

/-! ## Delivery in Main -/

class MainReady [Main] [BufferedCylinder.Day] : Prop where
  active : TwoRegionControl.Active TwoRegionControl.tTurn Day.launch Main.pulse
    (TwoRegionControl.e 210)

section
variable [Signal] [Main]

/-- Full ideal pulse. -/
def ideal := Main.pulse + Signal.total

/-- Delivery against ideal on the early main ball, through shear and plus.
Then exact through the unwinding (RT). -/
class MainDelivery [Day] [Capacity] [Event] : Prop where
  before {t} : t ≤ Day.launch → ideal t = Main.pulse t
  after {t} : Day.launch ≤ t → ideal t = Signal.total t
  early {t x} : t ∈ Icc tTurn tEnd → ‖x‖ ≤ ‖mainRadius‖ →
    JetBound {v | ‖v‖ ≤ ‖mainRadius‖} (regular t - ceval (ideal t)) x (Real.exp (-p.B 1030))
  late {t} : t ∈ Icc tBack tEnd → regular t = ceval (Signal.total t)

/-! ### Short windows with other exact descriptions -/

variable [SignalOK]

lemma ideal_eq_plans [FarApart] [Early] [Capacity] [Nominal]
    (main : Early.base.main = Main.pulse)
    (tail : Nominal.main = Signal.before)
    {t : 𝓡} (ht : t ≤ tBack) :
    ideal t = plans.main t := by
  change Main.pulse t + Signal.total t = Early.base.main t + Nominal.main t
  rw [SignalOK.total_eq_before ht, main, tail]

lemma ideal_eq_main {t : 𝓡} (hl : t ≤ Signal.launch) :
    ideal t = Main.pulse t := by
  rw [ideal, Pi.add_apply, SignalOK.total_zero hl, add_zero]

lemma ideal_eq_insignia [Insignia] [Embossed] :
    Set.EqOn ideal Insignia.pulse (Set.Icc tTurn 0.13) :=
  fun _ ht => (ideal_eq_main
    (ht.2.trans (le_trans (by norm_num) SignalOK.lt_launch.le))).trans (Embossed.agree ht)

end

/-! ## Pulse certification for the guard bands -/

open Guard

/-- After the beacon. -/
class MainVest [Insignia] [Main] [Signal] : Prop where
  vest : Vest 0.13 tEnd (ideal - Insignia.pulse)

/-- Minus collar certificate. -/
class SShield [Early] : Prop where
  guard : ∃ G : Guard.Wind,
    Tether G (fun t => VJet.ceval (Early.base.gap t))
        (Guard.sSpan ×ˢ {x | ‖x‖ = ‖Guard.sRad‖}) (Guard.logCost 168) ∧
    ∀ t ∈ Guard.sSpan, ∀ x : AsymptoticVector3, ‖x‖ =
      ‖Guard.sRad‖ → ‖clen (G t x) - clen x‖ < ‖Guard.sRad‖

end StableCascade.NominalLaunch

end

end OAI.MathematicalPhysics.NavierStokes
