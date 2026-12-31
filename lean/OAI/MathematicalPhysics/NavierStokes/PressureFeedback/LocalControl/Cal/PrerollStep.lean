module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalControl.Cal.Comparison
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.Helm.Roster
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Gallery.Lamp
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Cast.Floor
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Playbill
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Activation.Exposure
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Linearity
import OAI.Analysis.AsymptoticField.SpacetimeFrames


open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.StableCascade
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.LocalControl.Cal

open Analysis.AsymptoticField ChamberPackets PressureFeedback Set
open scoped FastCol FastVector ContDiff

/-!
## Calibration setting on nominal K runs
-/

section Setting

open FinalInsertion Cadence

/-! ### Reading a Picture on the full glued Euler trajectory -/

open VV MovingDomain

section
variable [p : Params] [Scale]
wvariable HarmonicTransfer.Return.Baseline

wvariable GridOK FinalInsertion.Archive

section
omit [FinalInsertion.Archive]

/-- Such late times necessarily lie on the station piece.
So we can use its clearance even on passive labels. -/
theorem clearance {a : Picture} (h : a.Shows)
    {d} (r : (a.carriage 0).RollsOut d) {W ε} (ok : route.OK W ε)
    {t} (ht : t ∈ (LaunchDepth.Track.screen t2) 0) {x} (hx : x ∈ arena) (late : 0.37 ≤ t) :
    Repinning.Safe t (seat ((a.carriage 0).movie d) 0 (t, x)) := by
  have last : t ∈ (LaunchDepth.Track.suffixBand t2) nodeV := by
    apply ok.route.suffix_anti ok.le le_rfl
    apply subset_thicken (Real.exp_pos _)
    show t2.gate t2.m ≤ t
    rw [GridOK.finish₂]
    exact GridOK.neck_lt.le.trans (le_trans (by norm_num) late)
  have station : t ∈ FinalInsertion.span := ⟨ht.1, ok.enter le_rfl le_rfl last⟩
  have stay := (r.stays le_rfl).mapsTo hx
  change (if nodeV < nodeV then d.leg nodeV else d.tail).send x ∈ arena at stay
  rw [ite_eq_right (lt_irrefl _)] at stay
  unfold seat
  rw [r.look_through ⟨ht.1, last⟩ _ hx]
  exact h.safe (t, d.tail.send x, Stage.reed.phase _ + 0)
    ⟨station, stay, trivial⟩

wvariable ReferenceMotion.Safety

theorem cozy_of {a : Picture} (h : a.Shows)
    {d} (r : (a.carriage 0).RollsOut d)
    (v : (a.carriage 0).Travel pen (a.start 0) a.pack 0 d)
    {t} (ht : t ∈ (LaunchDepth.Track.screen t2) 0) {x} (hx : x ∈ arena) :
    let y := seat ((a.carriage 0).movie d) 0 (t, x)
    Repinning.Safe t y ∧ core t y := by
  obtain ⟨_, _, ok⟩ := v.route_ok
  intro y
  have hs : Repinning.Safe t y := by
    rcases le_total t 0.37 with he | hl
    · exact ReferenceMotion.Safety.early he _
        ((v.journey.tour (Nat.zero_le _)).size (t, x) ⟨ht, hx⟩)
    · exact clearance h r ok ht hx hl
  exact ⟨hs, hs.here, Cast.clearance_of_safe hs⟩

open Gallery
wvariable Gallery.Review FinalInsertion.Playing FinalInsertion.Footage

/-- Throughout the chosen nominal play, labels are safely in the core. -/
theorem cozy {t} (ht : t ∈ (LaunchDepth.Track.screen t2) 0) {x} (hx : x ∈ arena) :
    Repinning.Safe t (action (t, x)) ∧ core t (action (t, x)) := by
  rw [show action = _ from sleeve_eq 0]
  exact cozy_of Footage.shows (Playing.rolls 0) (Playing.travel 0 0) ht hx
end

wvariable ReferenceMotion.Safety VV.Bridge Gallery.Matinee Relay.Helm.Fitted HarmonicTransfer.FarApart

theorem on_screen [NearlyInternal.ColKernelTheory] {a : Picture} (h : a.Shows) : OnScreen a := by
  have p := Archive.plays h
  obtain ⟨d, r⟩ := Bridge.engage (p.fit 0)
  have v := Bridge.play r (p.plays 0 0)
  let Y := seat ((a.carriage 0).movie d) 0
  have e := v.journey.tour (Nat.zero_le _)
  have read : EqOn a.source (SupplementaryPaths.aura arena Y) era := by
    intro t ht
    rw [Picture.source_of a _ v (Cast.stageScreen ht), Cast.stageLit ht, one_smul]
  refine ⟨Y, _, _, e, v.journey.wake.zero, ?_, fun _ => Picture.source_of a _ v, read, ?_⟩
  · intro t ht x hx
    exact cozy_of h r v ht hx
  · intro t ht
    rw [vort, read ht]
    have w := e.euler.toCurrent.velocity t
    rw [MovingDomain.fibre_prod_of_mem (Cast.stageScreen ht)] at w
    exact w.curl_glow

end

/-! ### Taking variations -/

section
wvariable

theorem magnify_ne : magnify ≠ 0 := (cpowN_pos _).ne'

open Metric

theorem pair_magnified (f : 𝓡 × AsymptoticVector3 → AsymptoticVector3)
    (reg : RegularOn f (ball 0 1 ×ˢ univ))
    (g : AsymptoticVector3 → AsymptoticVector3)
      (eqn : ∀ x, g x = magnify • deriv (fun z => f (z, x)) 0) (y) :
    Magnified (fun z => f (z, y)) (g y) ∧
    Magnified (fun z => MovingDomain.labelCurl f (z, y)) (ccurl univ g y) := by
  have ho := (isOpen_ball.prod isOpen_univ : IsOpen
    (ball (0 : 𝓡) 1 ×ˢ (univ : Set AsymptoticVector3)))
  have hn (x) := ho.mem_nhds (x := (0, x)) ⟨mem_ball_self one_pos, trivial⟩
  have d (x) := (reg.regAt (hn x)).hasDerivAt_dot
  let h := MovingDomain.freeze (MovingDomain.dot f) 0
  have e : g = fun x => magnify • h x := by
    funext x
    rw [eqn, (d x).deriv]
  rw [e]
  unfold Magnified
  constructor
  · rw [inv_smul_smul₀ magnify_ne]
    exact d y
  · -- Curl commutes with taking the fixed-space variation.
    have hq := ((reg.labelCurl ho).regAt (hn y)).hasDerivAt_dot
    rw [MovingDomain.dot, MovingDomain.dirDerivWithin_labelCurl (reg.regAt (hn y))] at hq
    rw [ccurl_smul_post, inv_smul_smul₀ magnify_ne]
    exact hq

open Surveys ReturnCalibration Coupon
wvariable FinalInsertion.Footage Repinning.Sales

theorem magnified_air [VJet.ColFunctions] (c) (t) (y) :
    Magnified (fun z => (footage c z).pack.ambient t y) ((bid c).incident t y) := by
  have h := Repinning.Sales.ambient_tangent (Footage.bid c) t y
  rw [Repinning.Pack.incident_smul] at h
  exact h

omit [Repinning.Sales] in
theorem magnified_at (c) (t)
    (reg : RegularOn (fun p => (footage c p.1).source t p.2) (ball 0 1 ×ˢ univ)) (y) :
    Magnified (fun z => (footage c z).source t y) (estimate c t y) ∧
    Magnified (fun z => vort (footage c z).source t y) (vort (estimate c) t y) := by
  apply pair_magnified _ reg
  intro x
  rw [Footage.estimate]
  rfl

end

public theorem setting [HarmCol] [NearlyInternal.ColKernelTheory] :
    WStep (HarmonicTransfer.FarApart GridOK FinalInsertion.Archive
      VV.Bridge Gallery.Matinee Relay.Helm.Fitted
        ReferenceMotion.Safety FinalInsertion.Footage Repinning.Sales) (: Setting) := by
  filter_upwards
  intros
  have dark (t) (ht : t ∈ Ports.hours) (early : t ∉ (LaunchDepth.Track.screen t2) 0) :
    SupplementaryPaths.light₂ 0 t = 0 :=
    not_ne_iff.mp fun ne => early
      ⟨ht, SupplementaryPaths.lighting₂.path GridOK.timed₂.laws (Nat.zero_le _) ne⟩
  have reg c t (ht : t ∈ Ports.hours) :=
    (Footage.joint c).comp (f := fun p : 𝓡 × AsymptoticVector3 => (p.1, t, p.2))
      (S := Metric.ball 0 1 ×ˢ univ)
      (RegularOn.id.fst.prod ((RegularOn.const t).prod RegularOn.id.snd))
      (fun _ m => ⟨m.1, ht, trivial⟩)
  exact ⟨magnify_ne, dark, Cast.stageScreen, fun _ => Cast.stageLit, Footage.joint, on_screen,
    fun c t ht y => (magnified_at c t (reg c t ht) y).1,
    fun c t ht y => (magnified_at c t (reg c t ht) y).2,
    fun c t _ => magnified_air c t⟩

end Setting

/-! ## Developing the columns -/

open Function
open Cadence ReturnCalibration Coupon Entry
open FinalInsertion Gallery LayerGeneration
open View VX.Spotlight

/-! ### Launching -/

section
wvariable View.Scene GridOK

section
wvariable Cast.Patrons

lemma silent (c) : ∀ t ∈ S.I, (bid c).incident t = 0 := by
  obtain ⟨_, runs, _⟩ := Cast.Patrons.take c
  intro t ht
  funext y
  exact runs.silent (x := (t, y)) ⟨Cast.Show.short.warm ht, trivial⟩

end

wvariable View.Booked Matinee Relay.Helm.Fitted LeadIn Dancers Coins FourierSynthesis.Machine
open VX.Theater

lemma table : LaunchTable S where
  launch := View.Scene.s
  middle := (View.Scene.f.trans Matinee.enter.symm).trans_le
    (Cast.Show.long.era.1.trans_eq Relay.Helm.Fitted.stop)
  late := by
    rw [View.Scene.f, show _ = scene.enter from Matinee.enter.symm]
    exact congrArg (Icc scene.enter) Relay.Helm.Fitted.stop
  early _ ht := (Cast.Show.short.warm ht).1
  times := Dancers.times
  seated := Booked.seats
  zone := View.Scene.zone
  chart := View.Scene.reg
  det t _ := View.Scene.det t
  image t _ := View.Scene.size t
  setting t ht :=
    have g := Cast.Show.short.warm ht
    (LeadIn.ambient g.1 g.2).trans (View.Scene.H t).symm

end

/-! ### Echoing

Loads at bookings are profiles on this very stove;
use stove comparison on the closed deep interval.
-/

section
variable [p : Params]
wvariable Activation.LampHeld Premiere Cache

lemma loads : Loads S fire.ψ (fun i => (panel i).profile (panel i).base) :=
  Activation.LampHeld.opens _ (represents_reprSeq _)

wvariable View.Booked Installed Inventory.Passage

lemma booked (warm : WarmTheorem) {k : RepresentativeSequence ChamberPersistence.Booking}
    (hk : Ev i, (rig i).accepts (k i)) :
    Bridge programs (fun i => (panel i).Λ) (fun i => (k i).echo) S fire (replays k) := by
  have pin : PinnedBank (fun i => (panel i).b) :=
    Installed.factory.mono fun _ h => h.slots.pins
  refine warm _ pin _ _ Booked.seats _ Inventory.Passage.burns _ _
    ⟨?_, hk.mono fun _ h => h.zero⟩ 500 le_rfl _ (hk.mono fun _ h => h.guest.goods.euler)
  exact fun _ _ r m => (loads r m).congr (hk.mono fun _ h => congrFun h.load.symm _)

lemma echoes (warm : WarmTheorem) {Z : ∀ i, (panel i).Knob} {K}
    (lights : Lights S fire K)
    (profile : Loads S K.ψ (fun i => (panel i).profile (Z i)))
    {k : RepresentativeSequence ChamberPersistence.Booking}
      {r : RepresentativeSequence ℝ} (visit : Ev i, (rig i).Visit (Z i) (k i) (r i)) :
    BridgeSpark programs K r (replays k) := by
  have poly : PolyGrowth r := (polyGrowth_scalePower (p.B 856)).mono <|
    visit.mono fun _ h => h.size.trans (le_abs_self _)
  refine (booked warm (visit.mono fun _ h => h.base)).tangent K r lights poly
    ⟨?_, visit.mono fun _ h => h.calm⟩
  exact fun _ _ rep m => (profile rep m).congr (visit.mono fun _ h => congrFun h.profile.symm _)

end

/-! ### Physics

* Emissions: gallery ramp and schedule.
* Late vorticity equation: gallery physics.
* Late momentum equation with incident source: use the schedule.
* Early versions: already in stove comparison.
-/

public theorem preroll [WarmTheory] : WStep
    (Installed Activation.LampHeld
      View.Booked View.Scene Relay.Helm.Fitted Inventory.Passage
      Matinee Cast.Patrons Cast.Schedule
      Dancers LeadIn LiveSound Recalled Flame
      GridOK ReferenceMotion.Safety Review Playing Footage) (: Preroll) := by
  filter_upwards [WarmTheory.invoke] with _ warm
  intros

  -- Vorticity and its velocity.
  have developed : Developed fire.w := by
    rw [Flame.same]
    refine ⟨LiveSound.reg, ?_⟩
    intro t y ht nz
    obtain ⟨_, hx, rfl⟩ := LiveSound.cover ht nz
    exact cozy ht hx
  have rides {t x} (ht : t ∈ (LaunchDepth.Track.screen t2) 0) (hx : x ∈ arena) :
      MovingDomain.dot action (t, x) = baseFlow fire t (action (t, x)) := by
    rw [baseFlow, Flame.same]
    exact LiveSound.rides ht hx
  have drive {t} (ht : t ∈ era) : Cage.Driven fire.w t (baseFlow fire t) := by
    rw [Flame.same]
    have m := Cast.stageScreen ht
    exact LiveSound.steers m _ fun _ => rides m

  have base : Setup S fire := {
    start := Inventory.Passage.burns
    developed := developed
    div _ ht := (drive ht).sol
    eqn _ ht := (drive ht).eqn
    self _ ht := by rw [Flame.same]; exact Recalled.ramp ht
    cold _ ht := (Cast.Schedule.cold ht).1
    profile := loads
    visits hk := ⟨(booked warm hk).curl, (booked warm hk).velocity⟩
  }
  refine ⟨S, fire, table, base, fun c => ?_⟩

  -- Calibration momentum.
  obtain ⟨K, _, h⟩ := Cast.Schedule.feature c
  refine ⟨K, {
    start := h.column.lights
    developed := ⟨h.reg, ?_⟩
    silent := silent c
    eqn := ?_
    self _ := h.emission
    cold _ ht := (Cast.Schedule.cold ht).2 c
    profile := h.column.engraved _
    visits hz := echoes warm h.column.lights (h.column.engraved _ hz)
  }⟩
  · intro t y ht nz
    obtain ⟨_, hx, rfl⟩ := h.places ht nz
    exact cozy ht hx
  intro t ht y
  exact h.eqn ht _ (fun _ hx => (rides (Cast.stageScreen ht) hx).symm) _ (.inl rfl) y

end PressureFeedback.LocalControl.Cal

end

end OAI.MathematicalPhysics.NavierStokes
