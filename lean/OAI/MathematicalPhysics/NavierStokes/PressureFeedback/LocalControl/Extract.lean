module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Cal.Comparison
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Geometry
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Factory
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Course
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.IncidentEstimates
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalProgram.Office
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.DiagnosticRightInverse
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Accounting
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Ports.Timing
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Tags.Lattice
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Paper III, prepared results

The main conclusion here, `PreparedResults`, has two parts on the reals:

* `Manufactures`: persistence (**one factory**, with knobs and all
  persistence, verification and pressure response laws), through the
  full experiment geometry.
* `Exhibits`: for any experiment requests (degrees, accuracy, signal,
  tests), within the allocation, a choice of time mesh at which the
  factories also perform both experiments.

Both for every sufficiently large integer slot ratio. The third part
is as in the calibration clause of Paper III intro persistence:

* a calibrated solution on **every scale sequence**: nominal Euler tuning
  and variations for matching defects, plus a factory at each member along the ultrafilter, with
  comparison to calibration variations.

In this last part the *adjusted nominal* variations and matching
equations are over the field of scales; the *prepared* variations
are real and the comparison through representatives has actual power
accuracy. `Successful` below assembles these results.

Thus, for example, one can:

1. Fix parameters, even fixing an initial part before choosing
   experimental degrees and accuracy (`allocation`).
2. Invoke `Exhibits` for every sufficiently large integer slot ratio.
3. Use a sequence of such ratios tending to infinity, with the
   corresponding mesh choices, for `Successful`.
4. For the resulting solution, along the ultrafilter the factories
   perform the experiments. Thus calibration, persistence and both
   experiments in the same geometry.

Also `ExperimentResults` by itself.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.Restart
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.LocalControl

open Analysis.AsymptoticField PressureFeedback PhysicalTransfer Experiment Filter Set
open scoped FastVector

/-!
## The matching defects in the calibration claim

Here we spell out aperture matching (through the full closed slot),
to identify which calibration variations have the comparison stated
in `Cal.Compared`.

* `Coupon.ideal` is the tuned nominal pose. Its records `H` and `J`
  are **total** port histories (no prefix perturbation convention);
  its emissions from `forecast` balance them with tiny error.
* `Code` indexes calibration variations, with `bid` and `estimate`
  the pose and velocity variations. In particular we have one matching
  **any** given unit bill of two defects, with pin fixed or with the
  specified eligible pin change. Compare the variations in Paper III RM.l;
  as there, we match in *variations*, i.e. using aperture readings
  of varying velocities to first order (specifically readings of
  the first variation). This is at fixed observation points and
  frames as in this solution.
* History conventions: `Ports`. Exterior field at warped child time;
  regular uses effective coefficients (`Pack.model`, varying by
  `Pack.effective`) in the layer equation. This vs matching coefficient
  has a narrow-radius suppression bound through main motion (`Hazy`).
  In particular changes to the pin on its interval don't act directly
  on that motion; see the pin equalities of `ReturnCalibration.Voucher`.
* All prices and protocols of this proof. In particular **unit bill**
  is two histories with the dial `PathExtensionBound` at cost 1, exterior muted
  through startup, set to zero off `hours`. Pin changes allowed via
  `Adjust`: zero or a rescaled difference of eligible commands (with
  a diagnostic witness); it is not an assertion that there is a
  nonzero such change.
-/

section
open Slot ReturnCalibration Coupon Repinning Ports MovingDomain
open scoped FastCol

variable [Scale] [p : Params] [Return.Baseline] [Base] [Coupon]

def sent (b : TwoRegionControl.Wind) (t : 𝓡) := send (b t)
def received (b : TwoRegionControl.Wind) (t : 𝓡) := receive (phi t) (b (phi t))
def kick (t : 𝓡) := receive (phi t) (fun _ => boost)

/-- Aperture matching and adjustment, for the tuned solution and in
variation respectively. See also `Voucher` (coupon prices etc.). -/
class Matching : Prop where
  regular : MovingDomain.PathExtensionBound dial.clock ideal.H (tier 299)
  effective : MovingDomain.PathExtensionBound dial.clock ideal.model (tier 299)
  exterior : MovingDomain.PathExtensionBound dial.clock ideal.J (tier 299)
  startup_mute : Mute ideal.J startup
  receive_balance : ∀ t ∈ Icc 0 last,
    ‖received forecast t + kick t + inward ideal.H t - ideal.H t‖ ≤ (tier 1030)⁻¹
  send_balance : ∀ t ∈ Icc 0 last,
    ‖sent forecast t + outward ideal.J t - ideal.J t‖ ≤ (tier 1030)⁻¹
  suppression : Hazy dial (ideal.H - ideal.model)
  pin_suppression (c) : Hazy dial (bid c).r
  calibrate {r e} : Adjust r → Tender dial e 1 →
    ∃ c, (bid c).r = r ∧
      (∀ t ∈ Icc 0 last,
        (bid c).h t = received (estimate c) t + inward (bid c).h t + e.1 t) ∧
      (∀ t ∈ Icc 0 last,
        (bid c).j t = sent (estimate c) t + outward (bid c).j t + e.2 t)

end

/-! ## Joint result; the calibrated solutions -/

section
open ChamberPackets LayerGeneration IV MovingDomain

/-- Existence of a calibrated solution along the scale sequence.

The constructor lists first the pieces of data (to `PressureFeedback.Relay.Helm`),
then the claims about the data:

* basics: exponent, timing and arena laws;
* tuning solution with calibration variations (`FinalInsertion.Footage`,
  `ReturnCalibration.Voucher`, `Matching`);
* factory with all laws, along the ultrafilter (`Installed`);
* alignment of the pressure gauge point: representing a smooth-side
  parcel in the issuing-office geometry (`Anchor.Valid`, `LocalProgram`
  laws; also regular-field propagator reserve);
* calibration comparison for **any** calibration code `c` (`PanelAir`,
  `Cal.Setting`, `Cal.Aligned`, `Cal.Compared`, `Cal.Preroll`).

In particular these comparisons hold for variations matching
`Matching`'s defects. -/
class inductive Successful [Params] [Scale] : Prop where
  | showtime
      [BufferedCylinder.Day] [BufferedCylinder.Hall] [Cadence.Encore] [Cadence.Act] [Material.Farm]
      [LaunchLabels.Address] [LaunchDepth.Cabinet] [ReferenceMotion.Plate]
      [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates]
        [FinalInsertion.Handoff] [FinalInsertion.Nominal]
      [Repinning.Base] [Return.Baseline] [ReturnCalibration.Coupon] [FinalInsertion.Surveys]
      [Scenery] [Cage.Cloud] [Cache] [Premiere]
      [Width] [FourierSynthesis.Machine] [ReturnCalibration.Coins] [AmbientField.TrajectoryColumnBounds]
      [LocalProgram.Clock] [LocalProgram.Office]
      [Anchor] [Vent] [Opening] [VX.Theater] [Relay.Helm]
      [FarApart] [Cadence.GridOK] [YardLaws]
      [FinalInsertion.Footage] [ReturnCalibration.Voucher] [Matching]
      [Installed]
      [Anchor.Valid] [LocalProgram.Compare] [LocalProgram.Velocity] [LocalProgram.Belts]
      [LocalProgram.Roots] [LocalProgram.Credit] [ReferenceMotion.Plate.Reserve] [Repinning.Profile]
      [PanelAir] [Cal.Setting] [Cal.Aligned] [Cal.Compared] [Cal.Preroll]

end

/-- The prepared results of Paper III. See the module introduction. -/
def PreparedResults : Prop :=
  ∀ᶠ p in separated,
    @Manufactures p ∧ @Exhibits p ∧ (∀ S : Scale, @Successful p S)

/-! ## Proof

We start with `Matching`.
-/

section
open ChamberPackets.Slot ReturnCalibration Coupon Repinning Ports MovingDomain
open scoped FastCol

private lemma residual {G : Type} [AddCommGroup G] {H H' T T' B B' : G}
    (eqn : H' - T' = B' - B) :
    B' + (T + T') - (H + H') = B + T - H := by
  rw [sub_eq_iff_eq_add.mp eqn]
  abel

theorem matching_step :
    WStep (FarApart Voucher Biases Airs) (: Matching) := by
  filter_upwards with p
  intros
  obtain ⟨reg, model, out, mute, haze, _, _⟩ :=
    Airs.resident Voucher.dial_ok Voucher.pin Voucher.resident
  refine ⟨reg, model, out, mute, ?_, ?_, haze, ?_, ?_⟩
  · intro t ht
    have h := request_h ideal (Icc_subset_hours ht)
    rw [Voucher.resident.balanced.request_eq, Prod.fst_sub, Pi.sub_apply,
      emit_h _ (Icc_subset_hours ht), emit_h _ (Icc_subset_hours ht)] at h
    have e : ideal.h t - inward ideal.h t = (received forecast t + kick t) -
        (received Base.source t + kick t) := by
      rwa [add_sub_add_right_eq_sub, eq_comm]
    rw [Pack.H, inward_add, Pi.add_apply, Pi.add_apply, residual e]
    exact Biases.inward t ht
  · intro t ht
    have h := request_j ideal (Icc_subset_hours ht)
    rw [Voucher.resident.balanced.request_eq, Prod.snd_sub, Prod.fst_sub, Pi.sub_apply,
      emit_j _ (Icc_subset_hours ht), emit_j _ (Icc_subset_hours ht)] at h
    rw [Pack.J, outward_add, Pi.add_apply, Pi.add_apply, sent, residual h.symm]
    exact Biases.outward t ht
  · intro c
    generalize hr : (bid c).r = r
    have adj : Adjust r := hr ▸ Voucher.adjust c
    cases adj with
    | zero =>
      -- Use the ideal clip itself twice, to get zero as such a normalized pin change.
      have z := Voucher.resident.cheap.bill.small
      simpa using Airs.normalized Voucher.dial_ok z z (s := 1) (by rw [norm_one]; trop)
    | move h h' hs _ =>
      exact Airs.normalized Voucher.dial_ok h h' (le_trans (by trop) hs)
  · intro r e adjust tender
    obtain ⟨c, hr, paid⟩ := Voucher.pay adjust tender
    refine ⟨c, hr, ?_, ?_⟩
    · intro t ht
      have h := request_h (bid c) (Icc_subset_hours ht)
      rw [paid.request_eq, Prod.fst_add, Pi.add_apply, emit_h _ (Icc_subset_hours ht)] at h
      rw [add_right_comm]
      exact sub_eq_iff_eq_add.mp h.symm
    · intro t ht
      have h := request_j (bid c) (Icc_subset_hours ht)
      rw [paid.request_eq, Prod.snd_add, Prod.fst_add, Pi.add_apply,
        emit_j _ (Icc_subset_hours ht)] at h
      rw [add_right_comm]
      exact sub_eq_iff_eq_add.mp h.symm

end

/-! ### Assembly, including extraction on the reals -/

theorem install :
    WStep (Awake Visits Geometry Outdoor Rated Auditory)
      (: Installed) := by
  filter_upwards [eventually_isSeparated] with p _
  intros
  constructor
  filter_upwards [Awake.rates, Awake.persistent, Awake.ticketed,
    Visits.slots, Geometry.layout, Outdoor.climate, Rated.pressure,
    Auditory.audible, Auditory.moments] with i a b c d e g h j k
  obtain ⟨n, eqn⟩ := Scale.integral i
  exact ⟨a, b, c, d, e.toRoom, Tags.windows ⟨n, eqn.symm⟩, g, h, j, k⟩

open IV MovingDomain

theorem conclude :
    WStep (FarApart Cadence.GridOK YardLaws
      FinalInsertion.Footage ReturnCalibration.Voucher Matching Installed
      Anchor.Valid LocalProgram.Compare LocalProgram.Velocity LocalProgram.Belts
      LocalProgram.Roots LocalProgram.Credit ReferenceMotion.Plate.Reserve Repinning.Profile
      PanelAir Cal.Setting Cal.Aligned Cal.Compared Cal.Preroll) (: Successful) := by
  filter_upwards with p
  intros
  exact .showtime

class Goal : Prop where
  step : WStep () (: Successful)

theorem prepared_proof [LocalControl.Goal] [Experiment.Endpoint] : PreparedResults := by
  filter_upwards [eventually_isSeparated, Goal.step] with p _ h
  have mk : Manufactures := by
    refine (Regime.extract (fun _ u bonus => ∃ R : Rig ⟨u, bonus⟩, R.Factory) ?_).choose_spec
    intro s
    cases @h s
    filter_upwards [Installed.factory] with i hi
    exact ⟨_, hi⟩
  exact ⟨mk, Endpoint.endgame mk, @h⟩

theorem experiments_proof [LocalControl.Goal] [Experiment.Endpoint] : ExperimentResults := by
  apply for_experiments
  filter_upwards [prepared_proof] with p hp using hp.2.1

end PressureFeedback.LocalControl

end

end OAI.MathematicalPhysics.NavierStokes
