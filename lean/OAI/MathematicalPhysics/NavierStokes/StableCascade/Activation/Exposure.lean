module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Activation.Passport
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.VX.License

/-!
# Sharp exposure

For a metered variation, sharpen the chronicle:

* Moment comparisons in the preparation layer, with nominal
  replay, and replay also of the varying impulse when `Lights` and `Engraved`
  match the given variation cue (when the meter is light).
* Late comparison for the primal field.
* Late momentum forecasts for invitations capturing the direction.
  These compare with representations of actual chamber variations:
  compact momenta (periodized curl, up to error), read at nudged positions.

No change of representatives for any of these. One chooses
input representatives, runs the chronicle, then invokes this
interface on the literal solution.

-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Activation

open Analysis.AsymptoticField PhysicalCascade Main ReturnCalibration
open LayerGeneration PressureFeedback ChamberPackets VX Entry Cage
open scoped FastCol FastVector

variable [Scale] [Params]
variable [Cache] [Premiere] [View] [Spotlight] [Width] [FourierSynthesis.Machine]

abbrev darkSpark : Spark := ⟨0, 0⟩

/-- Prepared comparisons with this literal variation. -/
structure Lamp (g : Grade) (i : ℕ) (E : Deep) (w u : R.Movie) : Prop where
  good : ∃ s, E.Good (Cache.p i) (Premiere.program i) (FourierSynthesis.Machine.spectrum i) 500 s
  early : EarlyMoments (Cache.p i) (Premiere.program i) w
  early_dot : EarlyMoments (Cache.p i) (Premiere.program i) u
  deep : DeepMoments (Premiere.program i) (g.precision i) w E.ω
  deep_dot : DeepMoments (Premiere.program i) (g.precision i) u E.tangent

/-- Matching in the warm leg. Any fitting spark (not just in columns). -/
structure Mirror (v : Cue) (light : Prop) (E : RepresentativeSequence Deep) : Prop where
  primal : Mimics Premiere.program Spotlight.fire.w (fun i => (E i).ω)
  wind : Sounds Premiere.program (fun t => NearlyInternal.cBs (Spotlight.fire.w t)) (fun i => (E i).ω)
  empty : light → v = 0 → BridgeSpark Premiere.program darkSpark 1 E
  flash (K : Spark) : light → Lights View.S Spotlight.fire K →
    Engraved View.S v K.ψ → BridgeSpark Premiere.program K 1 E

variable [Scenery] [Relay.Helm] [Theater]
variable [Almanac] [Cloud] [Downbeat]

/-- Late comparison. `velocity` is included for this exposure itself:
the induced velocity comparison with one derivative, even if only
vorticity values are wanted downstream. -/
structure Shine (g : Grade) (i : ℕ) (w : R.Movie) : Prop where
  close : ∀ t ∈ R.rest i, ∀ x, ‖w t x - (daylight i).w t x‖ ≤ (g.reserve i)⁻¹
  velocity : ∀ t ∈ R.rest i,
    bcNorm 1 (biotSavart (AmbientField.P i) (w t) - biotSavart
      (AmbientField.P i) ((daylight i).w t)) ≤ (g.reserve i)⁻¹

/-- Matching for late invitation. -/
def Pitch (v : Cue) (light : Prop) : Cargo.Invitation → Prop
  | .known k w => light ∧ ∃ K, Column View.S v K (.known k w)
  | .cast k kv pulse => light ∧ ∃ K, Column View.S v K (.cast k kv pulse)
  | .echo => v = 0
  | _ => light ∧ v = 0

abbrev Grade.speck (g : Grade) := error g.voucher ^ 2

/-- Sharp exposure on actual movie fields. -/
structure Engraving (g : Grade) (v : Cue) (light : Prop) (d : ∀ i, AmbientField.Raw.High i)
    (w u : RepresentativeSequence R.Movie) : Prop where
  warm : ∃ E, (Ev i, Lamp g i (E i) (w i) (u i)) ∧ Mirror v light E
  late : Ev i, Shine g i (w i)
  scan (q : Cargo.Invitation) {h} :
    Pitch v light q → q.Valid Theater.scene →
    (Ev i, Draft g i (d i) (h i)) →
    q.Winds Theater.scene Scenery.f h →
      ∃ r : RepresentativeSequence Report, ∃ M,
        (Ev i, Filed (bills i) (daylight i) (g.reserve i) (u i) (r i)) ∧
        Cargo.Forecast Theater.scene q g.speck M ∧ Agreement Cloud.sky r M g.speck

variable [Tests.Cuts] [Tests.Weight] [Screens] [Script] [Nominal] [Coupon] [Coins]

class Exposure : Prop where
  /-- Even an arbitrary variation is metered when sufficiently small. -/
  room {d : FeedIn.X} : ‖d‖ ≤ headroom → Tickles 0 d
  develop {g z a v d X D} {e j : RepresentativeSequence (R3 → R3)} {w u} {f k : ∀ i, R.Fax i} :
    Pass g z a → Tickles v d → Represents X a → Represents D d →
    (Ev i, R.Slip i (e i)) → (Ev i, R.Slip i (j i)) →
    (Ev i, R.Plays (X i) (D i) (e i) (j i) (w i) (u i) (f i) (k i)) →
    Engraving g v (Light d.2.1.1) (fun i => (D i).2.1.2) w u

lemma Tickles.zero [Exposure] : Tickles 0 0 :=
  Exposure.room (by rw [norm_zero]; exact (Real.exp_pos _).le)

/-- Correspondence used to open the activation chamber,
both for basic regularity and exposures. -/
class LampHeld : Prop where
  opens : Opens View.S Coins.ideal

end StableCascade.Activation

end

end OAI.MathematicalPhysics.NavierStokes
