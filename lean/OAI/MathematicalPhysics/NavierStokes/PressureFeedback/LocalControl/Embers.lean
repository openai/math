module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Theater
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPersistence.Persistence
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.VX.Step
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cargo.Manifest
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Activation.Exposure
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Prices

/-!
# Entry tickets and issuing pilot launches

Assemble persistence and issue tickets from entry. These let
every booked guest use persistence. See `ChamberPersistence.Seat` in `../ChamberPersistence/Screen.lean`:
one registration pairs with some launch impulse for each scaling.

Separately, when told the scaling and given agreement of the
tangent as well, we may need to obtain a launch impulse meeting
**both** persistence and a minted column, or even specify the
zero impulse. We don't try to do this with an arbitrary registration
from the ticket; issue both credentials together. Use `Entry.Given`
(which includes the conclusions of the warm calibration), exploiting
that entry works for *all* bookings and allowed scalings.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.IncompressibleFlow.Vorticity
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.Restart
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.LocalControl

open Analysis.AsymptoticField Filter ChamberPackets VX IV LayerGeneration Experiment

section
open scoped FastVector

variable [e : Params] [Scale] [Scenery] [Cage.Cloud] [Cache] [Premiere]
variable [Width] [FourierSynthesis.Machine] [ReturnCalibration.Coupon]
  [ReturnCalibration.Coins] [AmbientField.TrajectoryColumnBounds]
variable [Anchor] [Vent] [Opening]

variable {k : RepresentativeSequence ChamberPersistence.Booking} {r : RepresentativeSequence ℝ}

private def echo (v : RepresentativeSequence ChamberPersistence.Booking) :
    RepresentativeSequence Scan := fun i => (v i).echo

private abbrev visits (Z : ∀ i, (Width.panel i).Z → ℝ)
    (k : RepresentativeSequence ChamberPersistence.Booking) (r : RepresentativeSequence ℝ) :=
  Ev i, (rig i).Visit (Z i) (k i) (r i)

private lemma dark (v : visits 0 k r) :
    Entry.Dark Premiere.program FourierSynthesis.Machine.spectrum (echo k) := by
  refine ⟨v.mono (fun i h => ?_), v.mono (fun _ h => h.calm)⟩
  refine (smul_eq_zero.mp (h.profile.trans ?_)).resolve_left h.nonzero
  change (rig i).panel.profile 0 = _
  funext
  simp [Panel.profile, VortexLayer.profile]

variable [View] [Spotlight]

private lemma carried [Relay.Helm] [Theater] [Scenery.Playbill]
    {Z : ∀ i, (Width.panel i).Z → ℝ} {z : Keys}
    (hz : Represents Z z) (v : visits Z k r)
    {K q} (g : Column View.S z K q) :
    Entry.Carried Scenery.c Premiere.program FourierSynthesis.Machine.spectrum View.S
      Spotlight.fire (echo k) K r := by
  refine ⟨g.lights, ⟨?_, v.mono (fun _ h => h.calm)⟩,
    fun y h => Scenery.Playbill.active (g.kept y h)⟩
  intro X x hx hm
  exact (g.engraved Z hz hx hm).congr
    (v.mono fun i h => congrFun h.profile.symm (X i))

/-! ## Booked launches

Match the Euler launch via the base profile condition; invoke entry
to get registration with all priced scalings. Read tickets first
(transfer, to speak at finite prices), then the sharper offers on
a calibrated visit.
-/

variable (load : Entry.Loads View.S Spotlight.fire.ψ
    (fun i => (panel i).profile (panel i).base))
  (entry : Entry.EntryTheorem)

private abbrev voucher := fun i => ChamberPersistence.W (bills i)

private abbrev Pass (k : RepresentativeSequence ChamberPersistence.Booking) (R) :=
  Entry.Issued Scenery.c Premiere.program FourierSynthesis.Machine.spectrum View.S Spotlight.fire
    Scenery.launch voucher (echo k) (fun i => (k i).x) R

private abbrev Given (k : RepresentativeSequence ChamberPersistence.Booking) :=
  Entry.Given Scenery.c Premiere.program FourierSynthesis.Machine.spectrum View.S Spotlight.fire
    voucher (echo k) (fun i => (k i).x)

private lemma paid {R π} (hr : Ev i, |r i| ≤ (bills i).a 856) (g : Given k R r π) :
    Ev i, ChamberPersistence.Pairs (rig i).c (R i) (r i) (π i) ∧
      ChamberPersistence.Close (bills i) (rig i).s (k i) (r i) (π i) := by
  have cl := g.close (e.B 1000 * e.B 5000)
  simp_rw [scalePower_neg] at cl
  filter_upwards [hr, g.hand, cl] with i h hg hc using ⟨⟨h, hg⟩, hc⟩

variable [Scenery.Playbill] [Cache.Pins]
include load entry

private lemma book (hk : Ev i, (rig i).accepts (k i)) : ∃ R, Pass k R := by
  obtain ⟨_, scene⟩ := Scenery.Playbill.scene
  refine entry _ Cache.Pins.has _ _ _ _ _ _ _ scene 500 le_rfl _ (fun i => (k i).ε)
    (fun i => (k i).scan) _ _ ?_
  exact ⟨hk.mono fun _ h => h.guest,
    fun _ _ h hx => (load h hx).congr (hk.mono fun _ hok => congrFun hok.load.symm _),
    hk.mono fun _ h => h.zero⟩

private theorem tickets : Ev i, (rig i).tickets := by
  have seats : Ev i, ∀ k, (rig i).accepts k →
      ChamberPersistence.Seat (rig i).s (rig i).c (rig i).f k := by
    refine holds_all.mpr fun k => holds_imp.mpr fun hk => ?_
    obtain ⟨R, ok⟩ := book load entry hk
    have align := ok.align (e.B 1000 * e.B 5000)
    simp_rw [dist_eq_norm] at align
    refine holds_and.mpr ⟨align, holds_exists.mpr ⟨R, holds_and.mpr
      ⟨ok.good, holds_all.mpr fun r => holds_imp.mpr fun hr => ?_⟩⟩⟩
    obtain ⟨π, g⟩ := ok.offer r hr
    exact holds_exists.mpr ⟨π, paid hr g⟩
  exact seats.mono fun i h => ⟨rfl, rfl, fun hk => h _ hk⟩

private lemma enroll {Z} (v : visits Z k r) :
    ∃ R π, Given k R r π ∧
      (Ev i, ChamberPersistence.Qualified (rig i).s (rig i).c (rig i).f (k i) (r i) (π i)) := by
  obtain ⟨R, ok⟩ := book load entry (v.mono fun _ h => h.base)
  have hr := v.mono fun _ h => h.size
  obtain ⟨π, g⟩ := ok.offer r hr
  refine ⟨R, π, g, ?_⟩
  filter_upwards [ok.good, paid hr g] with i reg matchπ
  exact ⟨_, reg, matchπ⟩

private theorem issue [Relay.Helm] [Theater] : Minted where
  dark := by
    refine holds_all.mpr fun k => holds_all.mpr fun r => holds_imp.mpr fun v => ?_
    obtain ⟨_, _, hh, qual⟩ := enroll load entry v
    filter_upwards [qual, hh.zero (dark v)] with _ qual zero
    exact zero ▸ qual
  issue hz _ _ v K q g := by
    obtain ⟨_, _, hh, qual⟩ := enroll load entry v
    have hk := carried hz v g
    have good := hh.marked (Or.inr ⟨K, hk⟩)
    refine ⟨_, qual, good.mono (fun _ h => h.support), ?_⟩
    cases q with
    | known | cast =>
      intro Y y hy
      exact g.introduces y ▸ hh.nominal K hk hy
    | _ => exact False.elim g.introduces

end

public theorem ignite [Entry.EntryTheory]
    [KernelTheory] [KernelLawTheory] [ReturnLawTheory]
    [RN.SolverLawTheory] [Chamber.Families] :
    WStep (Activation.LampHeld Cache.Pins Staged Cargo.Afloat Scenery.Playbill
      AmbientField.TrajectoryColumnBounds.Prices Anchor Vent Opening)
      (Awake : Minted) := by
  filter_upwards [ChamberPersistence.persistence, Entry.EntryTheory.invoke, provided_ready]
    with p calcD entry rates
  intros
  have load : Entry.Loads View.S Spotlight.fire.ψ
      (fun i => (panel i).profile (panel i).base) :=
    Activation.LampHeld.opens _ (represents_reprSeq _)
  refine ⟨⟨rates, ?_, tickets load entry⟩, issue load entry⟩
  filter_upwards [calcD, Staged.stage, Cargo.Afloat.pilots.coerces,
    AmbientField.TrajectoryColumnBounds.Prices.basis.roll] with i hc hs hp he
  exact hc hs hp (fun t _ => he.sol t)

end PressureFeedback.LocalControl

end

end OAI.MathematicalPhysics.NavierStokes
