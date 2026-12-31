module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RP.Site
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.EchoOfStationSolution
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Playbill.Deck
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Statement
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.MovingDomain
open scoped OAI.Analysis.NormEstimates

open OAI.Analysis

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.RP.Campaign

open AsymptoticField Cadence MovingDomain PressureFeedback NonlinearStack PolarPhase SymbolAlgebra
open Set
open scoped Matrix Matrix.Norms.Elementwise

open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Playbill
  (house pAng through FinalID GhostID)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Playbill
  (Opened Premiered Semiplay Backdrop Deck)
open Playbill.FinalID Playbill.GhostID
open Motor
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning (Pack)
open BufferedCylinder (Day Hall Signal)
open Return (Baseline)
open HarmonicTransfer (FarApart)
open Material (Farm)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LayerMatching (Studio)

lemma rails : Volley.Rails Tray.prev Tray.cut := by decide

variable [AsymptoticField.Scale] [p : Params]

section

/-! ## Candidates -/

/-- Engine candidate: pose plus dials. The pilot fixes our center;
pose pack is relative to Ghost. -/
abbrev Customer := Candidate Dial

wvariable Playbill.GhostID Playbill.FinalID Notch CoupledStages.StageGeometry

/-- Absolute weather pack. -/
def pack (x : Customer) := g.x + x.1.b

/-- Center candidate. -/
def pilot : Customer :=
  ((Notch.velocity, f.seed - g.seed, 0, f.x - g.x), Notch.dial)

lemma pack_pilot : pack pilot = f.x := add_sub_cancel ..

wvariable Calendar BannerID

/-- Account per tray. -/
def counter (t : Tray) : Account desk Dial := ⟨wallet, pilot, t.radius⟩

/-- Trading account. -/
abbrev shop := counter .O

wvariable Tree

/-- Common crew for the station and earlier legs.
Only varies with dials, not with station motion or forces. -/
def crew (x : Customer) : LayerMatching.Cast PolarPhase.KP 5 :=
  ⟨f.seed, tree.choir x.2⟩

/-- Chord: launch beyond the fixed base. -/
abbrev music (x : Customer) :=
  banner.chord (crew x).m Playbill.through

/-- Section launch. -/
abbrev openingSong (x : Customer) (ξ : Playbill.pAng) :=
  LayerMatching.potential banner Playbill.through (crew x) ξ

/-! ## The standing order -/

wvariable BufferedCylinder.Day

/-- Deck for early legs. -/
def fleet : Playbill.Deck PolarPhase.KP 5 where
  b := banner
  m := Cadence.nodeStar
  d := PolarPhase.pr 450
  H := PolarPhase.pr 435
  p := p.B 447

wvariable BufferedCylinder.Hall LaunchLabels.Address
  ReferenceMotion.Plate Return.Baseline BufferedCylinder.Signal

/-- Earlier supplement at full crew. -/
def supplement (x : Customer) := fleet.fees Playbill.through (crew x)

/-- Offset in bill requests, chosen to balance at the pilot. -/
def intercept :=
  Repinning.request pilot.1.b - Repinning.emit (desk.selfField pilot.1) - Campaign.supplement pilot

/-- Desired pack receipt. -/
def order (x : Customer) : Repinning.Pack :=
  (pilot.1.b.r, intercept + Campaign.supplement x)

/-- Standing invoice: no leaf forcing yet; charge full stress,
not just leaders. -/
def booking (x : Customer) :=
  invoice desk x.1.v 0 (tree.posted banner desk Playbill.through x) 0 (order x)

end

/-! ## Early leg service

One deck serves every tray in reactivation. Its cut bills form
the supplement; we'll pay their increments at individual tray radii.
-/

section

private lemma wage [FarApart] (t : Tray) :
    ‖P.ell t.prev‖ ^ 2 / pr 450 ^ 2 ≤ t.radius / 2 := by
  cases t <;> rw [Tray.prev, Tray.radius, P.norm_ell]
  · trop [Tray.halves, P.rungs 0]
  all_goals rw [Tray.cut, P.norm_ell]; trop [Tray.halves]

wvariable FarApart Cadence.GridOK Depth₁ Ink

private lemma tests : fleet.Tests where
  station := toward
  depth hi := GridOK.star.lo.trans (Depth₁.gear.anti hi)
  lower := by tfast
  upper := by tfast
  pays := by unfold Studio.Pays; tfast
  sub := Ink.W.subset
  core := Ink.core.subset.trans (yard_mono (by norm_num))
  horiz i hi := by
    change ‖banner.dx i‖ = pr 435
    rw [Ink.surface.dx]
    exact (norm_spatial 435 440 i).trans (ite_eq_right hi)
  vert := by
    change ‖banner.dx 2‖ ≤ _
    rw [Ink.surface.dx]
    exact ((norm_spatial 435 440 2).trans (ite_eq_left rfl)).trans_le (by tfast)
  warrant := Ink.facts.warrant (by tfast) (Real.exp_le_exp.mp (by tfast))
    (Real.exp_le_exp.mp (by tfast))
  ticket := Ink.facts.reach (by tfast) ⟨le_rfl, by tfast⟩

wvariable Playbill.Backdrop YardLaws LayerMatching.Rates
  ReferenceMotion.Safety Studio.Issued

lemma fleet_open [LayerMatching.ServiceTheory] : fleet.Open :=
  tests.activate Studio.Issued.one

end

section

/-! ### Launch pricing -/

wvariable BannerID Material.Farm

abbrev Chord := Banner.Z KP → 𝓡

/-- Allowable chord for deployment. -/
structure Chime (p : Chord) : Prop where
  nice : banner.Nice p
  gated : banner.Gated p
  size : ∀ z ∈ banner.S, ‖p z‖ ≤ PolarPhase.pr 466
  patch : ∀ z ∈ banner.S, p z ≠ 0 → z.1 ∈ yard 6.28

wvariable Recall Playbill.GhostID Purpose

lemma fine {t x} (hx : (counter t).Here x) : tree.Fine t x.2 :=
  Purpose.ball (Purpose.mono t.last Recall.fine) hx.dial

wvariable FarApart
variable {x : Customer}

lemma chime [Ink] (hx : shop.Here x) : Campaign.Chime (music x) := by
  have f := Campaign.fine hx
  have l := (Purpose.service .O).loud f
  have t := l.voices.tone Ink.facts.ok
  refine ⟨t.toNice, t.gated, fun z _ => l.chord_bound (by tfast) (fun i _ => ?_) z, ?_⟩
  · rw [Ink.surface.ell]
    change ‖P.ell _‖ * _ ≤ _
    rw [P.norm_ell]
    trop [P.rungs i.castSucc]
  · intro z hz ne
    by_contra off
    apply ne
    rw [music, Banner.chord_on _ _ hz]
    exact Finset.sum_eq_zero fun i _ =>
      mul_eq_zero_of_right _ (Purpose.hush f i (Fin.le_last _) z hz off)

wvariable Playbill.Premiered Playbill.Semiplay
variable {t : Tray}

lemma issue (hx : (counter t).Here x) : fleet.Issue t.cut (crew x) where
  base := view.base.mono (Real.exp_pos _) (Real.exp_pos _) subset_rfl (by tfast) le_rfl (by tfast)
  loud :=
    let l := (Purpose.service t).loud (fine hx)
    ⟨(Real.exp_pos _).le, l.voices, fun i hi z hz => (l.bound i hi z hz).trans (by tfast)⟩

lemma trial {k} (le : k ≤ t.cut) {X} (h : (counter t).Plot X) :
    fleet.Trial k (crew ∘ X) where
  issue z hz := (issue (h.here z hz)).mono le
  π _ := Disc.const _
  m i hi :=
    (Purpose.service t).voices (fun z hz => fine (h.here z hz)) h.dial i (hi.trans le)

lemma song {X} (h : shop.Plot X) : Pulse banner.S (Campaign.music ∘ X) := by
  intro z hz
  simp only [Function.comp_apply, music, Banner.chord_on _ _ hz]
  exact Disc.sum _ (fun i _ => (Disc.const _).mul
    ((Campaign.trial le_rfl h).m i (Fin.le_last _) z hz))

lemma holds [Ink] (r : fleet.Open) (hx : shop.Here x) (ξ) :
    SupplementaryPaths.Holds Playbill.house (openingSong x ξ) :=
  (r.clear (issue hx) ξ).holds (Ink.core.subset.trans (yard_mono (by norm_num)))
    (fun _ h => (yard_mono (show (6.28 : ℝ) ≤ 8 by norm_num)) (view.holds h))

end

/-! ## Opening the counter

At station, the ghost data allows for absolute account translation.
Apply this with the recognition data at the pilot to get it settled.
-/

wvariable Assigned

lemma dial : desk.dial = launch.dial := by rw [Assigned.assignment]; rfl

wvariable FarApart Cadence.GridOK Playbill.Opened

lemma pin_g : Repinning.Pin desk.dial g.x := by
  rw [dial]
  exact fun _ ht => (Opened.ghost.resident 0).balanced.pin
    (PortEnvironment.Launch.step₂.pin (PortEnvironment.Launch.stepP.pin ht))

wvariable BufferedCylinder.Dates Cadence.Calendar Cadence.Routes
wvariable Motorway Hosted YardLaws Playbill.FinalID
variable [NearlyInternal.ColKernelTheory] [HarmFrame] [HarmCol]

lemma resonance {x : Customer} {S F} (hv : Slow x.1.v) (launch_eq : g.seed + x.1.p = f.seed)
    (reg : AsymptoticField.RegularOn S desk.D) (regF : AsymptoticField.RegularOn F desk.D) :
    Echo desk Playbill.house x.1 (air launch (pack x)) f.seed S F := by
  have w := Hosted.desk_world
  rw [← launch_eq]
  unfold Slow at hv
  rw [Assigned.assignment] at w hv reg regF ⊢
  exact Echo.at_station (by decide) _ w hv jornada_g.euler jornada_g.launch reg regF

wvariable Playbill.Premiered Recall Anchored Shape Purpose Canteen
variable [NonlinearStack.SolverTheory]

lemma settled : desk.Valid pilot.1 ∧ desk.ρ pilot.1 = booking pilot := by
  -- Pilot claim by design
  have pin : Repinning.Pin desk.dial f.x := by
    rw [dial]
    exact fun _ ht => (Premiered.finale.resident 0).balanced.pin
      (PortEnvironment.Launch.stepP.pin ht)
  have claim : Claim desk pilot.1 0 (order pilot) := by
    refine ⟨rfl, rfl, pin.sub pin_g, ?_⟩
    change _ = _ + (intercept + supplement pilot)
    rw [intercept, sub_add_cancel, add_sub_cancel]
  have reg : AsymptoticField.RegularOn (tree.actual banner desk Playbill.through pilot) desk.D :=
    ((ready Recall.fine Recall.slow).reg Shape.setup canteen climate Recall.slow).1
  -- With this claim and stress balance from Recall, Echo gives settlement
  have law := (Campaign.resonance (x := pilot) (F := 0)
    Recall.slow (add_sub_cancel ..) reg (.const 0)).law 0 (order pilot)
  rw [pack_pilot, slide_zero] at law
  exact law.mpr ⟨Recall.paid, claim⟩

/-! ## Station pricing -/

wvariable StressInverse.Law

lemma road (t : Tray) : (counter t).Road clearance where
  radius := t.radius_pos
  dial := Purpose.good
  center := settled.1
  climate := climate
  office := Hosted.desk_world.office
  mild := Recall.slow
  speed := by
    change desk.tier.speed * t.radius ≤ clearance
    rw [Hosted.tier]
    trop [t.radius_pos, t.max_radius]

lemma highway : shop.Road clearance := road .O

private lemma within (t) : shop.Within (counter t) :=
  highway.toOK.within_resize t.min_radius

lemma bid (t : Tray) : tree.Bid banner (counter t) t t.prev t.cut := by
  apply (Purpose.service t).bid canteen (road t) (fun _ => fine) Shape.setup t.prev_cut
  · exact fun _ hx => feed ((road t).calm hx)
  · change _ ≤ t.radius / 2
    unfold tariff
    rw [Hosted.tier, Real.exp_sub, Real.exp_log t.radius_pos]
    trop [t.radius_pos, Tray.halves]
  · change _ ≤ t.radius / 2
    rw [Hosted.tier, Real.exp_add, Real.exp_log t.radius_pos]
    trop [t.radius_pos, Tray.halves]

/-! ## Combined pricing -/

wvariable Ink Playbill.Semiplay Repinning.Purses

/-- Supplement increments are coupons.

At cut zero, before even the first P slot, there is a bill but
it is constant. For the increments through each tray, we can
charge on that tray's radius (`wage`). -/
private lemma coupon (r : fleet.Open) :
    shop.Coupon True (fun x => (0, 0, 0, intercept + Campaign.supplement x)) := by
  have ok := highway.toOK
  refine rails.coupon ok (fun k x => (0, 0, 0, intercept + fleet.fees k (crew x))) .O ?_ ?_
  · refine (Account.Coupon.const ok (0, 0, 0, intercept + fleet.fees 0 (crew pilot))).congr
      (fun x _ => ?_)
    have e : LayerMatching.Same 0 (crew pilot) (crew x) :=
      ⟨rfl, fun i hi => (Nat.not_succ_le_zero _ hi).elim⟩
    rw [r.same e]
  intro t _
  have road := Campaign.road t
  have d := road.climate.timing.dial
  have purse := Repinning.Purses.cash d
  refine Account.Coupon.within ?_ ok (within t)
  simp only [Prod.mk_sub_mk, sub_self, add_sub_add_left_eq_sub]
  refine .cash road.toOK ?_ (fun X h => purse.plot_sub
    (r.plot (trial le_rfl h)) (r.plot (trial (Tray.prev_cut t) h)))
  intro x hx
  refine purse.mono (r.upgrade d (issue hx) t.prev_cut) ?_
  change ‖banner.ell _‖ ^ 2 / _ ≤ _
  rw [Ink.surface.ell]
  exact wage t

/-- Ready at the final tray: combine the station bids
with repin cost (constant) and supplement coupon. -/
theorem quote (r : fleet.Open) : shop.Ready True (tree.leader .O) booking := by
  obtain ⟨_, mask, broker⟩ := Purpose.broker Recall.fine
  have ok := highway.toOK
  exact highway.ready Hosted.desk_world.sale mask broker
    (rails.quote ok .O (fun t _ => bid t) (fun t _ => within t))
    (.const ok (0, 0, pilot.1.b.r, 0)) (coupon r) _

end PressureFeedback.RP.Campaign

end

end OAI.MathematicalPhysics.NavierStokes
