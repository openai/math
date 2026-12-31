module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Dossier
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.Deployment
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Layout
public import OAI.Analysis.AsymptoticField.MovingDomain.ArcContinuation
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Lights
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.RegularStages.ActivationMemory
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Deletion.Engraving
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Airspace.Clear
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Invoice
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.Exhale
import OAI.MathematicalPhysics.NavierStokes.StableCascade.CascadeTransport.Chart.Calm
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Active
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Suppress

/-!
# The aperture requisition

Paper IV. We already have conditional observation (`Periscope`),
provided a sound dossier at the aperture, with calibration receipts.

Here, earning this on actual data. Combining the reservation and
course, we obtain an illuminated program under which sounding will
apply. We supply the calibration receipts including agreement with
the incident field. Finally we exhibit a sound dossier conveyed on
the signed probe and invoke the periscope there.

* `checkIn`: getting the aperture program.
* `authorize`: checking the program.
* `tether`: agreement for the actual incident field at aperture and
  Main radii; at the latter even through one time derivative.
* `loud`: beacon spatial variation even at finite resolution.
* `inflated`: agreement for the Main emission.
* `exhibition`: on the plus signed reference and any offered probe,
  exhibit a motion on which a null endpoint signal would recover
  weak regular and exterior signals.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates OAI.Analysis.PotentialTheory.BiotSavart
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace StableCascade.BeaconRegistration
open Analysis.AsymptoticField StableCascade FrameRegistration SensingAperture TwoRegionControl VJet
open Set
open scoped FastNormed FastVector FastRealJet FastCol FastMatrix FastVJet
open scoped Matrix Matrix.Norms.Elementwise Topology

section Inputs

open Scheme

/-! ## Aperture program -/

section Program
open NominalLaunch Transfer
open OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration hiding draft

section

wvariable Scheme Capacity NominalLaunch.Early Nominal Commission Slot.Stress
  Event Routes ReturnCalibration.Evening ReturnCalibration.Voyage

/-- Our aperture program from booking. -/
public class Plan : Prop where
  draft : draft = ⟨plans, ReturnCalibration.orders, Routes.ramps,
    ReturnCalibration.harbor.1, Voyage.move⟩

end

public theorem checkIn :
    WStep (Capacity NominalLaunch.Early Nominal Commission Slot.Stress
      Event Routes ReturnCalibration.Evening ReturnCalibration.Voyage)
      (Scheme : Plan) := by
  filter_upwards
  intros
  let sc : Scheme := ⟨⟨plans, ReturnCalibration.orders, Routes.ramps,
    ReturnCalibration.harbor.1, Voyage.move⟩⟩
  exact ⟨sc, ⟨rfl⟩⟩

end Program

/-! ## Correction on booking

Absolute meaning of the diagnostic velocity. It suffices through watches.
-/

section Correction
open ReturnCalibration Repinning Transfer

section
wvariable MainWind Return.Baseline Repinning.Base

lemma measured (x) {t} (ht : t ∈ swTime) {y} (hy : y ∈ swBall) :
    (readout x).1 t y = side (MainWind.get x) t y - side Base.source t y := by
  simp [readout, due, Repinning.request, emit, Bill.trim, regClip, Clip.trim, trimWind, ht, hy]
end

section
wvariable FarApart Repinning.Courses MainProjection

lemma diag {x} (hx : Ready x) {t} (hl : t ∈ Hyper.colRange times)
    (ht : tTurn ≤ t.col) {y} (hy : y ∈ room) :
    Event.wind t.col y + (readout x).1 t.col y =
      rSide⁻¹ • screen (Sun.program x) t (ofSide y) := by
  have ha : t.col ∈ swTime := ⟨ht, hl.2.2.trans watch.pack_back.le⟩
  have hb := room_swBall hy
  have h : ofSide y ∈ watch t.col :=
    Or.inr (Or.inr (Or.inl ⟨ha, y, hb, rfl⟩))
  rw [measured x ha hb, Courses.raw _ ha hb, add_sub_cancel,
    MainProjection.light hx _ (times_life hl) h]
  rfl

end

section
wvariable Sunfare

lemma before {x} (hx : Ready x) {t} (hl : t ∈ Hyper.colRange times)
    (ht : t.col ≤ tTurn) :
    screen (Sun.program x) t = 0 :=
  Sunfare.before hx ⟨(times_life hl).1, hl.1.represents.lt (Hyper.projectsTo_ofScientific ..)
    (ht.trans_lt (by norm_num [tTurn]))⟩
end

section
wvariable FarApart Repinning.Courses MainProjection Sunfare Sunset

/-- The booked corrective velocity agrees exactly with zero at the turn.
This detail is important for using a single predicted velocity across the join. -/
lemma touch : EqOn (harbor.1 tTurn) 0 room := by
  obtain ⟨x, hx, he⟩ := Sunset.record
  intro y hy
  obtain ⟨t, ht⟩ := Hyper.exists_projectsTo tTurn
  rw [← ht.col]
  have hl := ht.mem_colRange turn_mem_times
  change Event.wind t.col y + Evening.stored.1 t.col y = 0
  rw [he, diag hx hl ht.col.ge hy, before hx hl ht.col.le, Pi.zero_apply, smul_zero]
end

open RegularStages

wvariable FarApart BeaconRegistration.Plan Daybreak AtNoon Repinning.Courses MainProjection Sunfare

lemma inflated : Luff (screen Epoch.film.main.val) := by
  rw [AtNoon.main]
  intro t ht y hy
  rw [gust]
  split
  · rename_i ha
    rw [before Daybreak.held.ready ht ha.le, Pi.zero_apply, Pi.zero_apply, smul_zero,
      sub_zero, norm_zero]
    exact (Real.exp_pos _).le
  · rename_i ha
    have hs : t.col ∈ swTime := ⟨not_lt.mp ha, ht.2.2.trans watch.pack_back.le⟩
    rw [← diag Daybreak.held.ready ht hs.1 hy, Plan.draft]
    change ‖Event.wind t.col y + (readout Home.address).1 t.col y -
      (Event.wind t.col y + Evening.stored.1 t.col y)‖ ≤ _
    rw [add_sub_add_left_eq_sub]
    exact (Daybreak.held.drift.side.jet _ hs _ (room_swBall hy)).norm.trans (by tfast)

end Correction

section Authorize
open NominalLaunch Transfer
open OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration hiding draft

public theorem authorize :
    WStep (FarApart Capacity.PortLaw BeaconRegistration.Plan ReturnCalibration.SetSail Playback
      Repinning.Courses ReturnCalibration.MainProjection
        ReturnCalibration.Sunfare ReturnCalibration.Sunset
      Service NominalLaunch.Fits) (: Sized) := by
  filter_upwards with p
  intros
  constructor
  · exact Slot.degree_le
  · rw [Plan.draft]
    have drives := (Playback.plays.performs.issues
      SetSail.course.breeze SetSail.course.box).scan
    refine ⟨Playback.good, drives, ?_, Playback.plays.ramps, SetSail.course.breeze,
      fun _ h => touch h, SetSail.sweep⟩
    change ‖Early.base.q ^ 4‖ = SensingAperture.Q 1
    rw [Fits.q, norm_cpowN, SensingAperture.Q, one_mul]
  · rw [Plan.draft]
    change Offers Early.base.dwell Early.base.pilot
    rw [Fits.dwell, Fits.pilot]
    exact Service.offers

end Authorize

/-!
## Comparing at two scales

At aperture-scale compare pinned nominal to the commanded wave.
At the smaller Main radius we compare both to the ideal low pulse.
Here we use the return suppression estimates directly: both
differences have a history witness. These give tight agreement even
of *time derivatives*, on the windows.
-/

open NominalLaunch Transfer MovingDomain
open OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration hiding draft

namespace Comparison

variable [Scale] [Params]

lemma paid {t} (ht : t ∈ times) : t ∈ Ports.hours :=
  Ports.Icc_subset_hours ⟨(times_unit ht).1, (times_unit ht).2.trans Slot.one_lt_last.le⟩

section

wvariable FarApart ReturnCalibration.Pillar NominalLaunch.Main BufferedCylinder.Signal

/-- The pulse error has a very cheap history witness on dawn. -/
def Quiet (f : 𝓡 → FieldsAt) : Prop :=
  ∃ w, PathExtensionBound Coupon.dial.clock w fleck ∧
    EqOn w (fun t => resize (f t) - thin t) Anchor.dawn

variable {f : 𝓡 → FieldsAt}

lemma Quiet.value (q : Quiet f) {t} (ht : t ∈ Anchor.dawn) :
    ‖resize (f t) - thin t‖ ≤ fleck := by
  obtain ⟨w, h, e⟩ := q
  have a := (h.val.cjet_clock Pillar.dial_ok.clock (paid (reading_times ht))).norm
  rwa [e ht] at a

lemma Quiet.derivative [FrameRegistration.Anchor] [Anchor.Foreshadow]
    (q : Quiet f) {s : Stops} {i} {t} (ht : t ∈ (win s i).span)
    (diff : DifferentiableAt 𝓡 f t) :
    ‖resize (deriv f t) - thin' t‖ ≤ fleck := by
  obtain ⟨w, h, e⟩ := q
  have n : Anchor.dawn ∈ 𝓝 t := Icc_mem_nhds (span_beats ht).1 (span_beats ht).2
  have d₁ := resize.hasFDerivAt.comp_hasDerivAt t diff.hasDerivAt
  have d₂ := (thin_regular.regAt (x := t) Filter.univ_mem).diff.hasDerivAt
  have d : HasDerivAt w _ t := (d₁.sub d₂).congr_of_eventuallyEq
    (Filter.mem_of_superset n (fun _ hy => e hy))
  rw [thin', dirDerivWithin_one, derivWithin_univ, ← d.deriv]
  exact (h.dot.cjet_clock Pillar.dial_ok.clock (paid (span_times _ _ ht))).norm

end

wvariable BeaconRegistration.Plan ReturnCalibration.SetSail
  ReturnCalibration.Daybreak ReturnCalibration.Pillar

open ReturnCalibration.Home

/-- Pin identity over the scope interval. -/
lemma attach {t} (ht : t ∈ times) :
    address.1.H t = broad t + Transfer.gap t := by
  have hr : t ∈ Icc tEnter tBack :=
    ⟨(watch.enter_load.trans load_lt_approach).le.trans ht.1, ht.2.trans watch.pack_back.le⟩
  have pin := (Pillar.issued Daybreak.held.ready.pack).pin
    (Pillar.pin hr)
  rw [Repinning.Pack.H, Pi.add_apply, pin, Daybreak.held.anchor, broad, Plan.draft]
  exact SetSail.course.held hr

variable [HarmColShift]

wvariable FarApart Playback Capacity.PortLaw Delivered
  NominalLaunch.Fits Program.Reference BufferedCylinder.SignalOK

lemma tracks : Quiet broad ∧ Quiet address.1.H := by
  have d := Pillar.dial_ok
  obtain ⟨m, hm, em⟩ := Repinning.Suppress.miss_trace
    SetSail.course.breeze SetSail.course.box d
  -- On dawn the resized miss is precisely our CW pulse error:
  -- scaling and extending a low-degree jet commute.
  have broad_eq : EqOn m (fun t => resize (broad t) - thin t) Anchor.dawn := by
    intro t ht
    rw [em ht.1]
    beta_reduce
    rw [Repinning.Suppress.miss, Repinning.resize, map_sub, ← ccut_cscale (cscale Rc (plans.main t)),
      cscale_cscale, mul_div_cancel₀ _ (cpowN_pos _).ne']
    dsimp only [broad, thin, nick]
    rw [Plan.draft, ideal_eq_plans Fits.main Program.Reference.main (reading_sw ht).2]
    rfl
  have a : PathExtensionBound _ m fleck := hm.mono (by tfast)
  have b := Repinning.Suppress.gap_pathExtensionBound d
  refine ⟨⟨_, a, broad_eq⟩, _, a.add_same (b.mono (by tfast)) d.clock, ?_⟩
  intro t ht
  beta_reduce
  rw [broad_eq ht]
  beta_reduce
  rw [attach (reading_times ht), map_add, add_sub_right_comm]
  rfl

end Comparison

public theorem tether [HarmColShift] :
    WStep (BeaconRegistration.Plan ReturnCalibration.SetSail ReturnCalibration.Daybreak
      ReturnCalibration.Script ReturnCalibration.Pillar Repinning.Courses Sized
      NominalLaunch.Fits Program.Reference BufferedCylinder.SignalOK Anchor.Foreshadow
      Playback Capacity.PortLaw Delivered ReturnCalibration.Slate)
      (Tone : Tethered) := by
  filter_upwards
  intros
  obtain ⟨q, u⟩ := Comparison.tracks
  refine ⟨⟨?_⟩, ?_, ?_, fun _ ht => q.value ht, ?_⟩
  · intro t ht
    rw [(Script.reads (times_life (colRange_sub reading_times ht))).1]
    exact u.value ht.2
  · intro t ht
    rw [(Script.reads (times_life ht)).1,
      Comparison.attach ht.2, add_sub_cancel_left]
    exact (Repinning.Courses.tiny (Comparison.paid ht.2) (by tfast)).trans (by tfast)
  · intro s i t ht
    have paid := Comparison.paid (span_times s i ht.2)
    rw [(Script.reads (times_life (colRange_sub (span_times s i) ht))).2.2.1]
    exact u.derivative ht.2
      ((Slate.h Daybreak.held.ready.pack).hist.val.diff
        Pillar.dial_ok.clock.sheet paid)
  · intro s i t ht
    rw [broad', dirDerivWithin_univ]
    exact q.derivative ht ((broad_reg s).regAt (buffer_nhd ht)).diff

public theorem loud [HarmCol] [HarmColShift] :
    WStep (FarApart Tone Embossed BufferedCylinder.SignalOK Trill) (: Flare) := by
  filter_upwards
  intros
  constructor
  intro t hm ht
  have hr := (Icc_subset_Icc (by norm_num : (0.102 : 𝓡) ≤ 0.112)
    (by norm_num : (0.113 : 𝓡) ≤ 0.30)) ht
  have h := Tone.tone t ⟨hm, hr⟩
  have step (x) (hx : ‖x‖ ≤ 1) :
      ‖evalWide (Score.H t) x - ceval (ideal t.col) x‖ ≤ fleck := by
    rw [← eval_resize, ← eval_nick, ← ceval_sub]
    exact (cjet_ceval_unit _ (by trop [hx])).norm.trans h
  have loud := Trill.loud ht
  rw [← ideal_eq_insignia (show t.col ∈ _ from
    ⟨(by norm_num [tTurn] : tTurn ≤ 0.112).trans ht.1,
      ht.2.trans (by norm_num)⟩)] at loud
  let x : AsymptoticVector3 := asymptoticUnitVec 0 + asymptoticUnitVec 1
  rw [← sub_add_sub_cancel _ (evalWide (Score.H t) x),
      ← sub_add_sub_cancel (evalWide (Score.H t) x) (evalWide (Score.H t) 0)] at loud
  have hx : ‖asymptoticUnitVec (0 : Fin 3) + asymptoticUnitVec 1‖ ≤ 1 := by
    trop [norm_asymptoticUnitVec (0 : Fin 3), norm_asymptoticUnitVec (1 : Fin 3)]
  have b := step _ hx
  rw [norm_sub_rev] at b
  trop [loud, b, step 0 (by simp)]

end Inputs

/-! ## Reading local weather at identity

Paper IV. Enter the aperture calculation on a played film; identify
the local field (slotting, Main and placement). The sail wind is a
special case, as Main has not yet entered.
-/

open RegularStages Deletion

section

variable [Scale] [Params] [Width] [Activation.Screens]

/-- Raw aperture data as read from film. -/
def board (s : Stops) (f : Film) : Dossier where
  s := s
  f := f.main.val
  w := f.main.vel
  k := f.k.vel
  pose :=
    let v := f.feed2.vel.2.2
    MCad.prod v.2.1 (MCad.prod v.1 v.2.2)

lemma board_pose (s : Stops) (f : Film) (t : Tm) :
    (board s f).pose t =
      let m := lookChart f.feed2.vel.2.2 t
      (m.2.1, m.1, m.2.2) := by
  simp [board, lookChart]

section
omit [Width] [Activation.Screens]

lemma feed1_eq {t} (ht : t ∈ Leg.sail.active)
    {u : Bundle.X} {g} (hu : look u t = Mask.bundle t g) :
    (lookFeed1 u.2.2.1 t).1 =
      let sl := lookSlotting u.1.1.1 t
      (sl.1, sl.2.1) := by
  change (look u t).2.2.1.1 = ((look u t).1.1.1.1, (look u t).1.1.1.2.1)
  rw [hu]
  rw [Leg.sail_active] at ht
  exact ite_eq_left ht

lemma feed2_eq {t} (ht : t ∈ Leg.issue.active)
    {u : Bundle.X} {g} (hu : look u t = Mask.bundle t g) :
    lookFeed2 u.2.2.2 t =
      let sl := lookSlotting u.1.1.1 t
      ((sl.1, sl.2.1), g.2.2.2) := by
  change (look u t).2.2.2 = (((look u t).1.1.1.1, (look u t).1.1.1.2.1), _)
  rw [hu]
  rw [Leg.issue_active] at ht
  exact ite_eq_left ht

lemma sail_pose {t} (ht : t ∈ Leg.sail.active)
    {u : Bundle.X} {g} (hu : look u t = Mask.bundle t g) :
    lookChart u.2.2.2.2.2 t = 0 := by
  change (look u t).2.2.2.2.2 = 0
  rw [hu]
  rw [Leg.sail_active] at ht
  simp [Mask.bundle, Mask.cut, ht.2.not_ge]
end

open Score
variable [Score] [Beacon] [Registry]

structure Unposed (f : Film) : Prop where
  base : f.pose.val = rest H J
  probe (t) : look f.pose.vel t = Mask.bundle t (Tangent.gear f.poseIn.vel t)

namespace Unposed

variable (s : Stops) {f : Film} (h : Unposed f)
include h

lemma slot {t} (ht : t ∈ Ico 0 1) :
    let r := board s f
    lookSlotting f.slotting.vel t = (r.k t + r.age t.col • H' t, r.rate t.col, r.age t.col) := by
  intro r
  change (look f.pose.vel t).1.1.1 = _
  rw [h.probe]
  change Tangent.slotting r.k f.d.vel t = _
  simp only [Tangent.slotting, Mask.cut, rush, lag, ite_eq_right ht.2.not_ge,
    add_zero]
  exact ite_eq_left (day_life ht)

open CascadeTransport SmTime

lemma rate {t} (ht : t ∈ Hyper.colRange times) :
    (board s f).rate t.col = f.slotting.vel.2.1 t :=
  congrArg (fun p => p.2.1) (h.slot s (times_day ht)).symm

/-- On the viscosity reading interval, the pose variation is given by the
registration scheme: no independent offset. -/
lemma row : EqOn (board s f).pose (board s f).helm row := by
  intro t ht
  have hi : t ∈ Leg.issue.active := by
    rw [Leg.issue_active]
    exact ⟨le_trans (by norm_num) ht.1.le, ht.2.trans (by norm_num)⟩
  have time : 0.129 ≤ t ∧ t < Age.last :=
    ⟨le_trans (by norm_num) ht.1.le, ht.2.trans ((by norm_num : (0.143 : Tm) < 1).trans
      Age.good.one_lt_last)⟩
  have e : lookChart f.feed2.vel.2.2 t =
      Tangent.chart (board s f).k f.offset.vel.1 t := calc
    _ = Mask.cut 0.129 Age.last t (Tangent.chart (board s f).k f.offset.vel.1 t) :=
      congrArg (fun p => p.2.2) (feed2_eq hi (h.probe t))
    _ = _ := ite_eq_left time
  have l : t < Tests.cut := ht.2.trans (by norm_num [Tests.cut])
  simp only [board_pose, e, Tangent.chart, ite_eq_right l.not_ge, add_zero, zero_smul]
  rfl

variable {s} [Rest.Law]

/-- Level and wind readout for a leg. `hu` displays the dossier wind.
`legX` identifies the nominal frame; `plain`, `probe`, `pose` identify
the pose components (group, slotting, Main) in the variation;
`main` supplies both versions of Main itself (requiring special
treatment during sail). -/
lemma read [HarmCol] {u} (hu : (board s f).Facing u)
    {l} (x : Dot (Air l).X) {t} (ht : t ∈ Hyper.colRange times) (ha : t ∈ l.active)
    (legX : x.l.val = (pour l f.pose.val f.main.val).1)
    (plain : level x t)
    (probe : let z := (forecast l).run x.l
             (z.r.r.r.l.vel t, (vapor z.l.vel t).1) =
               ((lookSlotting f.slotting.vel t).1, f.slotting.vel.2.1 t))
    (main : let z := (forecast l).run x.l
            trace z.r.r.r.r.val t = trace f.main.val t ∧
              trace z.r.r.r.r.vel t = trace f.main.vel t)
    (pose : (vapor ((forecast l).run x.l).l.vel t).2.2 = lookChart f.feed2.vel.2.2 t) :
    SightingLevel x t (f.slotting.vel.2.1 t) ∧ ∀ y ∈ room,
      localWind x t (ofSide y) = rSide • (u.velocity y t, u.variation y t) := by
  rw [h.base] at legX
  let z := (forecast l).run x.l
  have neutral := Chart.neutral H J f.main.val ha
  have wide : z.r.r.r.l.val t = H t := by
    change (prepare 1 l x.l.val).2.2.2.1 t = _
    rw [legX]
    exact congrArg (·.2.2) neutral
  have still : vapor z.l.val t = calm := by
    change vapor (prepare 1 l x.l.val).1 t = _
    rw [legX]
    exact congrArg Prod.fst neutral
  obtain ⟨k, r⟩ := Prod.mk.inj probe
  refine ⟨⟨congrArg Prod.fst still, r, congrArg (fun p => p.2.1) still, plain⟩, ?_⟩
  intro y hy
  rw [h.slot s (times_day ht)] at k
  rw [← h.rate s ht] at r
  change _ = (rSide • _, rSide • _)
  rw [← hu.base _ ht _ hy, ← hu.probe _ ht _ hy]
  dsimp only [z] at wide
  simp only [localWind, wide, k, r, main.1, main.2, pose, CascadeTransport.ident, dlin_id,
    Dossier.velocity, Dossier.variation, board_pose, Dossier.regular]
  simp only [evalWide, Slot.regField, ceval_add, ceval_smul, swing, ← add_sub_assoc]
  rfl

lemma sight [HarmCol] {u} (hu : (board s f).Facing u) (m : MainStitch f) :
    Sight f u where
  ok := hu.ok
  issue {t} ha hr := by
    have ht : t ∈ Hyper.colRange times :=
      ⟨Leg.active_mod ha, hr⟩
    refine h.read hu f.air2 ht ha rfl ?_
      (congrArg Prod.fst (feed2_eq ha (h.probe t))) ⟨rfl, rfl⟩ rfl
    have ht' : t < 0.35 := ht.1.represents.lt (Hyper.projectsTo_ofScientific ..)
      ((times_harbour ht).2.2.trans_lt (watch.back_lt.trans (by norm_num)))
    have z : (Tangent.gear f.poseIn.vel t).2.2.2.1 = 0 :=
      ite_eq_right fun h => ht'.not_ge h.1
    have e : (lookFeed2 f.feed2.vel t).2.1 = 0 :=
      (congrArg (fun p => p.2.1) (feed2_eq ha (h.probe t))).trans z
    exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  sail {t} ha hr := by
    have ht : t ∈ Hyper.colRange times :=
      ⟨Leg.active_mod ha, hr⟩
    refine h.read hu f.air1 ht ha rfl
      ⟨Chart.sim_default 0 t, Chart.sim_zero t⟩ (feed1_eq ha (h.probe t)) ?_ ?_
    · change trace 0 t = _ ∧ trace 0 t = _
      rw [Leg.sail_active] at ha
      obtain ⟨a, b⟩ := m.idle (t := t) (fun p => ha.2.not_ge (le_trans (by norm_num) p.1))
      rw [a, b, map_zero, MCad.zero_apply]
      exact ⟨rfl, rfl⟩
    · exact (Chart.sim_default 0 t).trans (sail_pose ha (h.probe t)).symm

end Unposed
end

/-! ## Assembling -/

open ClampProbe
open scoped DelayedFeedback.FastGL

section
open MaterialKernel ShellMeasurement

wvariable Palette Running Docking FrameRegistration.Registry Tests.Cuts

/-- Synthesis and recovery on any plus shot. -/
public class Watch : Prop where
  display (s : Shot space) :
    let f := plusRef.frame s
    ∃ l, Display f l ∧ l.Valid ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ m : Motion, ∃ ψ, Mirrors ε m l ψ ∧ Controls a m ∧ Illuminates a m ∧
          (∀ v h, NullSignal a m v h → Recovered f.k.vel f.main.vel)

end

section

open Hyper
variable [Scale] [Params]

wvariable FarApart Guard.Rooms Airspace.Fairway

/-- Early bounded-support source (from glow) + shell size control (from
sharp-probe estimate). These are enough in `Resonance`. -/
lemma clearance [HarmColOutgoing] {f : CapsuleExposure.Fax.X}
    (lit : CavityDisplay.Glows f) (b : AmbientField.Blend f)
    (s : AssayBounds.Sep (SmTime.trace f) (PressureLaw.cost 898.8)) : ClearShell f where
  blend := b
  source t ht := by
    obtain ⟨W, h⟩ := lit t
    refine ⟨NearlyInternal.cBs W, outgoing_cBs h.reg ?_ h.sol,
      fun _ hx => h.view (le_trans hx (by tfast))⟩
    intro x hx
    by_contra hn
    have le := norm_mono (by tfast) hx.le
    rw [norm_clen] at le
    exact (not_le_of_gt (by tfast)) (le.trans (h.early hn ht.2.2))
  shell t ht x hx := by
    have hr : ‖Guard.dRad‖ < ‖x‖ := by rw [hx]; tfast
    have hw := Airspace.Fairway.shell ht.2.2 hr (by rw [hx]; tfast)
    exact (s t (harbour_day ht) x hw).trans (by tfast)
end

section

wvariable FarApart AssayBounds.Sea PacketTravel.Direct
  PacketTravel.Reservation Activation.Screens Width

lemma boarding (s : Stops) {f : Film} (h : AssayBounds.Porch f) :
    ‖(board s f).pose‖ ≤ stepFee 696 := by
  change let v := f.pose.vel.2.2.2.2.2
         ‖MCad.prod v.2.1 (MCad.prod v.1 v.2.2)‖ ≤ _
  simp only [MCad.norm_prod]
  trop [h.pose]

end

section

wvariable FarApart Width.Poly Activation.Screens Tests.Instrument

lemma shipped {f : Film} {c : Ball.Case BPort}
    (h : AssayBounds.Sweep c f) (hc : Ball.Mega AssayBounds.purse c) :
    ‖f.k.vel‖ ≤ stepFee 696 := by
  rw [h.k]
  refine MCad.norm_le fun t => (hc.k t).trans ?_
  exact (mul_le_mul_of_nonneg_left (Ball.height_le _ _) (Real.exp_pos _).le).trans (by tfast)

end

section
wvariable Plateau Stage TangentLaw

lemma unposed {m f} (hv : Valid m f) (hg : Green m f.head.val) : Unposed f where
  base := (Plateau.header hv hg).toQuiet.pose hv
  probe t := by
    rw [← hv.pose.vel, (Plateau.header hv hg).toQuiet.poseIn hv, TangentLaw.look]

end

section
wvariable FarApart Outer Scheme PaletteLaw SignedShots Tests.Meter
  Plateau Stage TangentLaw AssayBounds.Admission Airspace.Fairway
  Running BlendLaw LightLaw
  Aura.Clipped Aura.Coda Activation.Pace

/-- Extract dossier data from an arbitrary probe of the all-positive
signed reference (both nominal and varied fields). -/
lemma inbox [HarmColOutgoing]
    (luff : Luff (ReturnCalibration.screen Epoch.film.main.val)) (a : Shot space) :
    let f := plusRef.frame a
    Unposed f ∧ MainStitch f ∧ ∃ s, (board s f).Sound := by
  intro f
  have p := PaletteLaw.painted (flat true)
  have q := SignedShots.platform (flat true)
  have hv : Valid plusRef.mode f := q.valid a
  have hg : Green plusRef.mode f.head.val := by
    unfold f Fixture.frame plusRef
    rw [q.good.head]
    exact p.green
  have hp := unposed hv hg
  have porch := AssayBounds.Admission.porch hv hg (q.sweep a) (q.mega a)
  obtain ⟨s, hs, he⟩ := Outer.echo
  refine ⟨hp, hv.mainStitch, s, ?_⟩
  obtain ⟨v, w⟩ := LightLaw.main hv
  obtain ⟨b, c⟩ := BlendLaw.main hv
  have same : (board s f).f = Epoch.film.main.val := p.main _
  exact ⟨shipped (q.sweep a) (q.mega a), boarding s porch, hp.row s,
    clearance v b porch.sea, clearance w c porch.sep,
    hs, by rw [same]; exact he, by rw [same]; exact luff⟩

end

public theorem exhibition [HarmCol] [HarmColOutgoing] :
    WStep (ReturnCalibration.Daybreak ReturnCalibration.AtNoon Repinning.Courses
      ReturnCalibration.MainProjection ReturnCalibration.Sunfare
      FarApart Outer PaletteLaw SignedShots Tests.Meter
      Plateau Stage Rest.Law TangentLaw AssayBounds.Admission Airspace.Fairway
      Running BlendLaw LightLaw
      Aura.Clipped Aura.Coda Activation.Pace Periscope
        BeaconRegistration.Plan ReturnCalibration.SetSail)
      (Docking Watch : Exhibitor) := by
  filter_upwards
  intros
  let d : Docking := ⟨Scheme.draft.chart⟩
  have w : Watch := by
    constructor
    intro a f
    obtain ⟨hp, stitch, s, good⟩ := inbox inflated a
    obtain ⟨u, l, hu, ticket, room, act⟩ := Periscope.examine (board s f) good
    refine ⟨l, ?_, ticket.toValid, act⟩
    refine ⟨fun ht => room _ ht, ?_, u, hp.sight hu stitch, ?_⟩
    · rw [ticket.clock]
      exact fun ht => hp.rate s ht
    · rw [ticket.clock]
      exact ticket
  refine ⟨d, w, ?_, ?_⟩
  · change PacketTravel.Reservation.tickets.Aperture Scheme.draft.chart
    rw [Plan.draft]
    exact ReturnCalibration.SetSail.aperture
  · intro a
    obtain ⟨l, h, _⟩ := w.display a
    exact ⟨l, h⟩

end StableCascade.BeaconRegistration

end

end OAI.MathematicalPhysics.NavierStokes
