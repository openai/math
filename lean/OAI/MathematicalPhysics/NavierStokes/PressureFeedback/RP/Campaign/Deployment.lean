module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RP.Campaign.Response
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Edition
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RP.Affidavit.Deposition
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.DeepLedger

/-! # Path-zero deployment

Relay through earlier legs, then conclude `pulsation`.
Given a request (appeal), we get actual Euler solutions
around the incumbent on an analytic disc, all from
the very first launch.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.RP.Campaign

open Analysis.AsymptoticField Cadence MovingDomain PressureFeedback NonlinearStack PolarPhase
open SymbolAlgebra DifferentialLayer Set
open scoped FastCol Asymptotic.FastAngles Matrix Matrix.Norms.Elementwise

open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Playbill
  (house pAng through FinalID GhostID)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Playbill
  (Opened Premiered Semiplay Backdrop Theatre slot)
open Playbill.FinalID Playbill.GhostID
open Motor
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning (Pack)
open BufferedCylinder (Day Hall Signal)
open Return (Baseline)
open HarmonicTransfer (FarApart)
open Material (Farm)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LayerMatching (Studio)

open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths
  (LaunchedMotion Journey charge light₁ Warranty Roll)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning (Redeems Fee)
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse (Tier)

/-! ## The certificate -/

section

variable [Scale] [p : Params]

section

abbrev SheetField := Pt KP → AsymptoticVector3

wvariable BannerID BufferedCylinder.Day BufferedCylinder.Hall Material.Farm

abbrev manifest (U) := Ledger.turn (card U rough) banner.da

/-- Price on a path piece (or on all of J), through P angles.
On a piece we only use each ledger day in the restricted domain. -/
structure Passage (U : Set 𝓡) (d : 𝓡 → ℝ) (Y : 𝓡 → SheetField) : Prop where
  tag {z} : ‖z‖ < 1 → banner.Tag (space U) (Y z)
  pulse : Pulse (manifest U).dom Y
  reg {z} : ‖z‖ < 1 → RegularOn (Y z) (manifest U).dom
  day {z t} : ‖z‖ < 1 → t ∈ U →
    MovingDomain.LineExtensionBound ((manifest U).day t)
      (now (Y z) - now (Y 0)) (pr 466 / d t)

wvariable Repinning.Base Return.Baseline BufferedCylinder.Signal
  Playbill.FinalID CoupledStages.StageGeometry

/-- Deployment at a fixed placement `g`, billing through the
ordinary shutter. No claim on the **constant** pack defect. -/
structure Deployment
    (g : AsymptoticVector3 → AsymptoticVector3)
      (F : Playbill.pAng → StressInverse.Vec) (q : Repinning.Pack)
    (Y : 𝓡 → SheetField) (x : 𝓡 → Repinning.Pack) (a : 𝓡 → Chord) : Prop where
  center : Y 0 = f.YP 0
  pass : Passage J (d₁ 0) Y
  song : Pulse banner.S a
  chime : ∀ z, ‖z‖ < 1 → Chime (a z)
  plot : Pack.Plot x
  run : ∀ z, ‖z‖ < 1 → ∀ ξ,
    SupplementaryPaths.LaunchedMotion J Playbill.house (yard 7) t1.launch g
      (f.seed + banner.slice ξ (a z)) (banner.sect ξ (Y z))
      (x z).ambient (z • F ξ)
  fee : ∀ z, ‖z‖ < 1 → Repinning.Fee D (x z - x 0)
    (Tier.P.repin * limit) (Tier.P.issue * limit)
      (Tier.P.diagnose * limit)
  repin : ∀ z, ‖z‖ < 1 → (x z).r = (x 0).r + z • q.r
  bill : ∃ b, ∀ ξ, ∀ z, ‖z‖ < 1 → Repinning.Redeems D (x z)
    (b + (SupplementaryPaths.charge house (banner.sect ξ (Y z)) (light₁ 0) + z • q.bill))

wvariable Tree

/-- Response at the last tray radius, to any request
at that budget, given a station kick. -/
class Pulsation : Prop where
  deliver {j F q} : Kicked j F → Repinning.Fee D q (Tier.P.repin * limit) limit limit →
    ∃ g Y x a, Deployment g F q Y x a

end

section
wvariable FarApart BufferedCylinder.Day BufferedCylinder.Hall Ink

lemma turn_ok [Playbill.Theatre] (i) {z : ℝ} (hz : Tier.P.H ≤ z) :
    (Ledger.turn (card (LaunchDepth.Track.screen t1 i) z) banner.da).OK :=
  Ledger.OK.turn (Theatre.fixed .Strip i (by trop) hz) (fun k => (Ink.facts.ok.da k).ne')

lemma manifest_ok [Playbill.Theatre] (i) : (manifest (LaunchDepth.Track.screen t1 i)).OK :=
  turn_ok i (by trop)

wvariable Assigned Anchored Datebook

omit [FarApart] in
lemma ledger : pantry.ledger = (Ledger.turn (card V low)) banner.da := by
  rw [Anchored.ledger, Assigned.assignment, Datebook.da, Ink.surface.da]
  rfl

private lemma thinner : (manifest V).sheet.Sub pantry.ledger := by
  rw [ledger]
  refine VorticityClearance.turn_sub (L := card V rough)
    (M := card V low) subset_rfl (fun _ _ => subset_rfl)
    (fun _ _ v hv => ?_) banner.da
  exact (StressInverse.cap_mono (by trop) (by trop) (by trop) v).trans_lt hv

end

section

/-! ## Patch agreement suffices -/

wvariable FarApart GridOK BannerID Playbill.Backdrop Playbill.Theatre YardLaws

abbrev patch := route.patch 0

/-- Fares through all patches. -/
private lemma glue {Y : 𝓡 → SheetField} {X : 𝓡 → ℕ → SheetField}
    (pass : ∀ i ≤ nodeStar, Passage (route.piece i) (d₁ i) (fun z => X z i))
    (matchup : ∀ i ≤ nodeStar, ∀ z, ‖z‖ < 1 → EqOn (Y z)
      (X z i) (manifest (patch i)).dom) :
    Passage J (d₁ 0) Y := by
  have ok := Playbill.air_route toward
  have sub (i) : (manifest (patch i)).dom ⊆ (manifest (route.piece i)).dom :=
    fun _ h => ⟨Roll.patch_piece h.1, h.2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    refine .of_flick (fun t x hx _ _ a => ?_)
    obtain ⟨i, w⟩ := Playbill.cover toward (Nat.zero_le _) hx.1
    have m (θ) := matchup i w.end_ z hz (show (t, x, θ) ∈ _ from ⟨w.at_, hx.2⟩)
    rw [m, m]
    exact ((pass i w.end_).tag hz).flick ⟨w.band, hx.2⟩ a
  · intro x hx
    obtain ⟨i, w⟩ := Playbill.cover toward (Nat.zero_le _) hx.1
    exact ((pass i w.end_).pulse x ⟨w.band, hx.2⟩).congr fun z hz =>
      (matchup i w.end_ z hz ⟨w.at_, hx.2⟩).symm
  · intro z hz
    have o := (YardLaws.region 8).preimage
      (f := fun x : AsymptoticVector3 × pAng => x.1) (by fun_prop)
    exact ok.patch_glue o (Nat.zero_le _) (fun i _ hi =>
      (((pass i hi).reg hz).mono (sub i)).congr (matchup i hi z hz))
  · intro z t hz ht
    obtain ⟨i, w⟩ := Playbill.cover toward (Nat.zero_le _) ht
    have stk : ((manifest J).day t).dom ⊆ (manifest (patch i)).dom :=
      fun _ h => ⟨(w.stay launch h.2).at_, h.1.2⟩
    rw [w.parallel]
    have sub' : ((manifest J).day t).sheet.Sub ((manifest (route.piece i)).day t) :=
      ⟨fun _ h => ⟨sub i (stk h), h.2⟩, fun _ _ h => h⟩
    refine (((pass i w.end_).day hz w.band).restrict sub').congr (fun x hx => ?_)
    have o : IsOpen (manifest (patch i)).dom :=
      Banner.open_sheets ((route.open_patch 0 i).isOpen.prod (YardLaws.region 8).isOpen)
    have e z hz := now_congr ((matchup i w.end_ z hz).eventuallyEq_of_mem (o.mem_nhds (stk hx)))
    exact congrArg₂ (· - ·) (e z hz) (e 0 (by simp))

end

/-! ## Replay

For a pulsed station solution, run journeys through
all frozen sections, with the early leg service for
the common launch. At the pilot take the incumbent;
both options are warranted by the same deck.

This gives actual equations at deployment, and captures
the deployment trajectory on all patches by our films
(`agrees`). Also reconcile the combined port charge.
-/

wvariable Tree BannerID CoupledStages.StageGeometry Playbill.FinalID
wvariable BufferedCylinder.Day BufferedCylinder.Hall ReferenceMotion.Plate LaunchLabels.Address

/-- Early leg film. -/
def leg (x : Customer) (i) := fleet.action i Playbill.through (crew x)

/-- Film per journey piece. -/
def film (x : Customer) (j : Kick) (i : ℕ) :=
  if i < nodeStar then Campaign.leg x i else station x j

abbrev sampleAt (Y : ℕ → SheetField) (ξ) (i) := banner.sect ξ (Y i)

lemma last (x j ξ) : Campaign.sampleAt (film x j) ξ fleet.m = stationAt x j ξ := by
  change banner.sect ξ (film x j nodeStar) = _
  rw [film, ite_eq_right (lt_irrefl _)]

lemma first (x j ξ i) (hi : i < fleet.m) :
    Campaign.sampleAt (film x j) ξ i = fleet.motion i Playbill.through (crew x) ξ := by
  change i < nodeStar at hi
  unfold sampleAt
  rw [film, ite_eq_left hi]
  rfl

wvariable Playbill.GhostID BufferedCylinder.Signal Material.Farm Repinning.Base Return.Baseline

/-- For each section, a replay through the deck. -/
def Reply (x : Customer) (j : Kick) (F : Playbill.pAng → StressInverse.Vec) (Y : ℕ → SheetField) :=
  ∀ ξ, fleet.Air Playbill.through (crew x) ξ (stationAt x j ξ) (yard 7) (sampleAt Y ξ) (pack x) (F ξ)

section

wvariable Playbill.Backdrop

variable {x : Customer} {j : Kick} {F : Playbill.pAng → StressInverse.Vec} {Y : ℕ → SheetField}
variable (h : Reply x j F Y)
include h

private lemma Reply.run (ξ) :
    SupplementaryPaths.LaunchedMotion J Playbill.house (yard 7) t1.launch
      (WindingPlacement.gate₁ 0) (openingSong x ξ)
      (banner.sect ξ (Y 0)) (pack x).ambient (F ξ) := by
  rw [← Backdrop.roll.laws.start_zero]
  have y := (h ξ).journey
  exact (y.tour (Nat.zero_le _)).congr (eqOn_refl ..) y.wake.zero.symm (eqOn_refl ..)

private lemma Reply.agrees (r : fleet.Open) {i} (hi : i ≤ nodeStar) :
    EqOn (Y 0) (film x j i) (manifest (patch i)).dom := by
  rintro ⟨t, y, θ⟩ mem
  let ξ := θ - banner.theta y
  have e := (h ξ).agrees r (last x j ξ) (first x j ξ) (Nat.zero_le _) hi
    (show (t, y) ∈ _ from mem)
  change Y 0 (t, y, banner.theta y + (θ - banner.theta y)) =
    film x j i (t, y, banner.theta y + (θ - banner.theta y)) at e
  rwa [add_sub_cancel] at e

end

wvariable Notch

/-- The full booking leaves us a constant bill error:
the desk reference charge replaced by the ghost request plus offset. -/
private def overhead :=
  Repinning.request g.x + intercept - SupplementaryPaths.charge Playbill.house desk.Y desk.fade

private lemma reconcile [VJet.ColFunctions]
    {x j F Y} {z : 𝓡} {q : Repinning.Pack}
    (a : Restored x j F (order x + z • q))
    (h : Reply x j F Y) (ξ) :
    Repinning.Redeems D (pack x)
      (overhead + (SupplementaryPaths.charge house (sampleAt Y ξ 0) (light₁ 0) + z • q.bill)) := by
  refine ⟨a.pin, ?_⟩
  rw [pack, Repinning.request_add, a.claim.request, (h ξ).bill]
  change _ = overhead +
    (charge house (stationAt x j ξ) (light₁ nodeStar) + supplement x + z • q.bill)
  rw [a.billed, overhead]
  change _ + (_ + ((intercept + supplement x) + z • q.bill)) = _
  abel

wvariable FarApart GridOK Ink Playbill.Backdrop Purpose Recall Playbill.Premiered Semiplay

section

wvariable YardLaws Datebook SupplementaryPaths.Warranty Routes
  Cadence.Calendar BufferedCylinder.Dates Repinning.Weather
variable [NearlyInternal.ColKernelTheory] [HarmFrame]

private lemma replay (r : fleet.Open) {j F q X} (k : Kicked j F) (h : Response j F q X) :
    ∃ Y : 𝓡 → ℕ → SheetField, Y 0 = f.YP ∧
      ∀ z : 𝓡, ‖z‖ < 1 → Reply (X z) (z • j) (z • F) (Y z) := by
  classical
  refine ⟨fun z => if z = 0 then f.YP else route.join (film (X z) (z • j)), by simp, ?_⟩
  intro z hz
  have hx := h.plot.here z hz
  dsimp only
  split_ifs with he
  · subst z
    rw [h.pilot_eq] at hx
    rw [h.pilot_eq, zero_smul, zero_smul]
    -- At the pilot, use the incumbent itself
    intro ξ
    refine r.replay (issue hx) ?_ ?_
    · have y : sampleAt f.YP ξ = f.yP ξ := funext fun i => f.sect_YP ξ i
      have song : openingSong pilot ξ = f.mint ξ := by
        have e : crew pilot = f.castP := by
          unfold crew Playbill.Show.castP
          rw [Recall.choir]
          rfl
        rw [openingSong, e, view.launch]
      change Journey route house (yard 7) WindingPlacement.gate₁ (openingSong pilot ξ)
        (sampleAt f.YP ξ) (pack pilot) 0
      rw [song, y, pack_pilot]
      exact (incumbent ξ).thru Backdrop.roll toward
    · exact fun p m => (h.center (site m.1 m.2 (banner.theta p.2 + ξ))).symm
  · intro ξ
    have a := h.restored z hz
    exact r.join (issue hx) (launch.forecast (.refl _) a.pin) (k.late z ξ)
      (holds r hx ξ) (a.tour ξ) (last _ _ _) (first _ _ _)

end

/-! ## Piece prices

Station: absolute aprons/differences over the ghost station price.
Leg: through a lens on the leg ledger, using proximity to stage
reference.
-/

wvariable Depth₁ Playbill.Theatre

private lemma leg_fee (r : fleet.Open) {i} (hi : i < nodeStar) {X} (h : shop.Plot X) :
    Passage (Playbill.slot i) (d₁ i) (fun z => Campaign.leg (X z) i) := by
  have l : fleet.Lens launch i (fun _ => rough) := by
    refine ⟨r, hi, manifest_ok i, fun t _ => ?_⟩
    change R₁ i ^ 2 * pr 302 ≤ rough
    have hp := r.pos.trans_le (r.deep hi.le)
    trop [hp, Depth₁.gear.anti (Nat.zero_le i), GridOK.top₁]
  have play := trial le_rfl h
  have earn (z) (hz : ‖z‖ < 1) := l.ready.earned (play.issue z hz) hi
  have n := earn 0 (by simp)
  have sub : (manifest (Playbill.slot i)).dom ⊆ (fleet.stage i).S := fleet.band_stage
  refine {
    tag := fun hz => fleet.tag Ink.W.symm.subset (earn _ hz)
    pulse := fun q hq => (l.ready.recital play hi).y q (sub hq)
    reg := fun hz => (earn _ hz).playedY.reg.mono sub
    day := ?_
  }
  intro z t hz _
  have b := earn z hz
  let seat := Real.exp (10 ^ 70 * Params.B p 447) / R₁ i ^ 2
  have diff := l.kinematic b.playedY.toNice n.playedY.toNice (A := seat)
    (fun q hq => um_trans' (b.y_close q hq) (n.y_close q hq))
  refine (diff.restrict ((fleet.page launch i (fun _ => rough)).day_sub t)).mono ?_
  have a := hi.le.trans star_le
  trop [Depth₁.line.one_le a t, Depth₁.line.ceiling a t]

wvariable Assigned YardLaws Datebook BufferedCylinder.Dates Cadence.Calendar Routes
wvariable Playbill.Opened Hosted Anchored Shape Canteen StressInverse.Law Motorway
variable [NearlyInternal.ColKernelTheory] [HarmFrame] [HarmCol]
variable [SolverTheory] [PantryAPI] [CellTheory]

omit [Playbill.Backdrop] [Playbill.Semiplay] [Theatre] in
private lemma station_fee {j F q X} (h : Response j F q X) :
    Passage V dStar (fun z => station (X z) (z • j)) := by
  have k := Shape.matched
  have c z hz := (h.restored z hz).caught
  have v := highway.pulse h.plot
  have cost (z) (hz : ‖z‖ < 1) : MovingDomain.LineExtensionBound pantry.ledger
    (now (station (X z) (z • j))) (pr 465) := by
    have paid := Affidavit.aside_fee.mono (show pr 338 ≤ pr 465 by trop)
    refine ((k.absolute (c z hz) (highway.ride (h.plot.here z hz)) ?_ ?_).add_same paid).congr
      (fun _ _ => (sub_add_cancel ..).symm)
    · rw [Hosted.tier]; trop
    · intro i _
      change tax (p.B 462) - P.w _ ≤ _
      apply Real.exp_le_exp.mp; unfold tax
      trop [P.rungs i.castSucc]

  exact {
    tag := fun hz => (c _ hz).weave.tag_lay Anchored.world_ok le_rfl rfl _
    pulse := fun p hp =>
      (k.pulse c h.mark v.position v.velocity p (site hp.1 hp.2 p.2.2)).fst
    reg := fun hz => ((cost _ hz).fst.filed.reg Anchored.pantry_ok.epoch.ok.sheet).mono thinner.dom
    day := fun {z t} hz _ => ((((cost z hz).sub_same (cost 0 (by simp))).restrict thinner).restrict
      ((manifest V).day_sub t)).mono (by trop [one_d t, d_price t])
  }

private lemma piece_price {j F q X} (r : fleet.Open) (h : Response j F q X)
    (i) (hi : i ≤ nodeStar) :
    Passage (route.piece i) (d₁ i) (fun z => film (X z) (z • j) i) := by
  rcases hi.eq_or_lt with rfl | hi
  · simp only [film, ite_eq_right (lt_irrefl nodeStar)]
    rw [Roll.station]
    exact station_fee h
  · simp only [film, ite_eq_left hi]
    rw [Roll.leg hi]
    exact leg_fee r hi h.plot

/-! ## Deployment -/

wvariable SupplementaryPaths.Warranty Repinning.Weather Repinning.Purses

private lemma deploy (r : fleet.Open) : Pulsation := by
  constructor
  intro j F q k fee
  have c : Covered desk (0, 0, q) limit := by
    apply Covered.fee highway.office highway.radius.le
    rw [dial, Hosted.tier]
    exact fee
  obtain ⟨X, h⟩ := reactivate r k c
  obtain ⟨Y, e, m⟩ := replay r k h

  refine ⟨WindingPlacement.gate₁ 0, fun z => Y z 0, pack ∘ X, music ∘ X, {
    center := by rw [e]
    pass := glue (piece_price r h) (fun _ hi z hz => (m z hz).agrees r hi)
    song := song h.plot
    chime := fun z hz => chime (h.plot.here z hz)
    plot := (Pack.Plot.const g.x).add h.plot.pose.b
    run := fun z hz ξ => (m z hz).run ξ
    fee := ?_
    repin := ?_
    bill := ⟨_, fun ξ z hz => reconcile (h.restored z hz) (m z hz) ξ⟩
  }⟩
  · intro z hz
    have a := (h.plot.here z hz).money.fee
    rw [dial, Hosted.tier] at a
    simp only [Function.comp_apply, pack, h.pilot_eq, add_sub_add_left_eq_sub]
    exact a
  · intro z hz
    change g.x.r + (X z).1.b.r = (g.x.r + (X 0).1.b.r) + z • q.r
    rw [h.pilot_eq, (h.restored z hz).claim.r, add_assoc]
    rfl

end

theorem pulsation
    [SolverTheory] [PantryAPI]
    [NearlyInternal.ColKernelTheory] [HarmFrame] [HarmCol]
    [CellTheory] [LayerMatching.ServiceTheory] :
    WStep (FarApart GridOK Ink Playbill.Backdrop Purpose Recall Premiered Semiplay
      Assigned YardLaws Datebook Depth₁ Opened Hosted Anchored
      Shape Canteen StressInverse.Law Motorway Theatre
        Warranty Routes Cadence.Calendar BufferedCylinder.Dates
      Repinning.Weather Repinning.Purses LayerMatching.Rates ReferenceMotion.Safety Studio.Issued)
      (: Pulsation) := by
  filter_upwards
  intros
  exact deploy fleet_open

end PressureFeedback.RP.Campaign

end

end OAI.MathematicalPhysics.NavierStokes
