module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.Scores
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VolleyCalendar
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Shell
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Armor

/-!
# Selling P stress

The EP and P-alone solver epochs call the P island acoustics,
via broker transactions.

* Replay property, static: the same launch reeds, restricted to
  the yaw with E angles evaluated. This holds also though clearance
  amplitudes take input spin from Ghost.
* I beacon and O ordinary transactions: given stress commands,
  deliver a dial change at the probe. For the beacon, wave masks
  must be calibrated on the P observation patch.
* Extra price for I bias at EP: through the wider temporal widths
  of the preceding (Proto) stage.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ApertureScript

open Analysis.AsymptoticField Set
open scoped FastCol

variable [Scale]

open NonlinearStack MovingDomain StressInverse PortEnvironment
open scoped Matrix Matrix.Norms.Elementwise

variable [Params]

def replay (u : Reed PolarPhase.K) (v : Reed PolarPhase.KP) :=
  v.weak = u.weak ∧ v.v = u.v ∘ PolarPhase.projectZ

wvariable CoupledStages.Harp RP.Harp

class HarpReplay : Prop where
  focus (i) : i < 2 → replay
    (CoupledStages.focus.booth (PolarPhase.embP i)).reed (RP.focus.booth i).reed
  halo (i) : 2 ≤ i → replay (CoupledStages.halo.booth (PolarPhase.embP i)).reed (RP.halo.booth i).reed

abbrev speedEP : ℝ := PolarPhase.pr 362.2 / ‖PolarPhase.P.ell 1‖ ^ 2
abbrev speedRP (i : Slot 5) : ℝ := PolarPhase.pr 443 / ‖PolarPhase.P.ell i.castSucc‖ ^ 2

wvariable CoupledStages.StageGeometry CoupledStages.Calendar
  RP.BannerID RP.Calendar HarmonicTransfer.Return.Baseline Badge

class GiftEP : Prop where
  bias : let d := CoupledStages.desk .proto
         ∀ x ∈ CoupledStages.banner.W, ∀ t ∈ d.U, ∀ a ∈ d.clock.width t,
         Fare (fun s => CoupledStages.world.draw (CoupledStages.focus.isle.offer 12 0)
           (t + s * a, x)) (PolarPhase.pr 424)

class CounterEP : Prop where
  focus (m : Masks) :
    let d := CoupledStages.desk .duo
    d.Masked m → (∀ i, Armor d chiP (m i)) → ∀ w, d.Fast w →
    CoupledStages.focus.isle.Shell CoupledStages.banner
      {12} d (fun _ => speedEP) (d.stress (broadcast m w))

class CounterRP : Prop where
  focus (m : Masks) : RP.desk.Masked m → (∀ i, Armor RP.desk chiP (m i)) → ∀ w, RP.desk.Fast w →
    RP.focus.isle.Shell RP.banner {1} RP.desk speedRP (RP.desk.stress (broadcast m w))
  halo (S) : RP.desk.Slow S →
    RP.halo.isle.Shell RP.banner {5} RP.desk speedRP (RP.desk.stress S)

end PressureFeedback.ApertureScript

end

end OAI.MathematicalPhysics.NavierStokes
