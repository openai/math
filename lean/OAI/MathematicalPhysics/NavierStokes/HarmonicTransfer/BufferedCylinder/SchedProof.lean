module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Calendar
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Plant
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.LoopProof
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Scheduling.BuildingSymmetryScore
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.DepthAndReplayHelpers
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Track
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PulseSuperposition
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Installing a schedule in the winding theater

Use the gate spacing of a `Track` to set the dates. Install a `Kit`:
the loop is the tail theater's last short path; its individual shapes
are the same as the spot plays. Apply the abstract scheduling theorem
to book that kit (see `Score`).

Now there are two schedules, both starting in a rest:
* the one used to attain symmetry at a shallow launch;
* the actual one with a deep launch, with its initial part again
  given by a `Track`. We certify its gate plays.

Issue a signal realizing the actual schedule. Its stress dip is zero
on the whole deep path; like the command it has exact rests of sufficient
width. This part does not depend on a chosen dynamics (we use a dummy
tube only to extract the needed geometric bounds).
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Signature
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.BufferedCylinder.Scheduling

open Analysis.AsymptoticField Asymptotic.Wind Set
open scoped FastCol

variable [Scale] [p : Params]

namespace Installation
open Day TwoRegionControl Excursion

/-! ## Setting gate dates -/

lemma pow_pos (i) : 0 < (power i)⁻¹ := inv_pos.mpr (cpowN_pos _)
lemma pow_norm (i) : ‖power i‖ = e i := norm_cpowN _

section
variable [Day]

lemma gate_mark : gate h = tReset := sub_add_cancel ..

variable [DayOK]

lemma width [FarApart] : legWidth ≤ loom.tick * deck.width := by
  rw [DayOK.width, Loom.tick]
  trop [one_lt_turns, DayOK.mesh]

lemma tick [FarApart] : legWidth ≤ loom.tick := by
  unfold Loom.tick
  trop [one_lt_turns, DayOK.mesh]

variable [Play.Laws]

lemma unit_laws : (trackAt 1).Laws aperture scoreErr :=
  (trackAt_setup zero_lt_one norm_one).laws

lemma gate_le {i} (hi : i ≤ passes) : gate i ≤ park :=
  hi.eq_or_lt.elim (fun e => e ▸ le_rfl) fun e => (unit_laws.gate_lt e le_rfl).le

lemma gate_near : ‖park - tReset‖ < 1 := by
  rw [← gate_mark]
  exact (unit_laws.norm_gate DayOK.proper le_rfl).trans_lt norm_loopScale_lt

lemma norm_to_mark : ‖tReset - launch‖ = scoreTime := by
  rw [← gate_mark]
  exact (unit_laws.norm_launch DayOK.mark).trans norm_loopScale

lemma dates [FarApart] : Dates where
  gate_mark := gate_mark
  gate_strict := unit_laws.gate_lt
  gate_norm := fun e l => (unit_laws.norm_gate e l).trans norm_loopScale
  launch_lt := unit_laws.launch_lt
  gate_le := gate_le
  launch_norm := fun l => (unit_laws.norm_launch l).trans norm_loopScale
  reset_le := gate_mark ▸ gate_le DayOK.mark
  park_lt := lt_straight gate_near
  near := gate_near
  launch_lo := sub_le_comm.mp (col_lt (pow_pos _).le (by
    rw [norm_to_mark, norm_inv, pow_norm]
    trop [])).le
  launch_hi := le_sub_comm.mp (col_lt
    (sub_pos.mpr (by rw [← gate_mark]; exact unit_laws.launch_lt DayOK.mark)).le (by
      rw [norm_to_mark, norm_inv, pow_norm]
      trop [])).le
  wide := width

end

/-! ## Shallow kit -/

lemma narrow [FarApart] {T P} (g : Arena T P univ scoreTime) : Arena T P univ legWidth :=
  { g with good := fun hd => (g.good hd).time width_leg_pos (by trop []) }

section
variable [Day] [DayOK]

lemma frame : theater.Frame aperture scoreErr := DayOK.law.toFrame

lemma dcap : ‖deck.s.len loom.d.cap‖ = loom.turns ^ 3 := frame.len_dcap

lemma dcap_le [FarApart] : ‖deck.s.len loom.d.cap‖ ≤ dn 1e-10 := by
  trop [dcap, DayOK.mesh, one_lt_turns]

variable [Hall] [HallOK]

lemma short_can : deck.Can Hall.r Day.short loom.tick loom.d.cap .nil .nil :=
  frame.can_short HallOK.castle.size_norm le_rfl

lemma timing [Dates] : kit.Timing :=
  ⟨Dates.near, short_can.performs.time_pos, short_can.performs.norm⟩

lemma short_replays :
    deck.Replays aperture scoreErr Hall.r Day.short loom.tick loom.d.cap .nil .nil :=
  frame.replay.replays short_can

lemma shallow_loop [Dates] [FarApart] : Loop Hall.root deck shortPlay legWidth where
  good := fun {δ} _ =>
    ((short_replays.good δ).time width_leg_pos Dates.wide).space (Real.exp_pos _)
      (by trop [dcap_le, dcap, one_lt_turns])
  family := Quiet.Grouped.via (Quiet.Grouped.iff.mpr short_replays.family) NearlyInternalOn.id
  image t := by
    let i := Day.short.runs.idx t
    have hi : i < Day.short.length := short_can.performs.runs_n ▸ Day.short.runs.idx_lt _
    have d := (short_can.depth hi).le
    exact ⟨_, _, short_can.fits.mono d,
      (deck.s.norm_len_mono short_can.fits d).trans dcap_le, fun δ _ =>
        short_replays.f δ hi (subset_thicken short_can.performs.min (Day.short.runs.row_idx _))⟩

lemma anchor_nil (δ) : deck.anchor Hall.r δ .nil = id :=
  frame.alignment.anchor_nil HallOK.castle.size_norm δ

variable [Play.Laws]

lemma dive_start {t} (ht : t ≤ 1 / 4) : (dive Hall.root deck).Rest t id := by
  have p := frame.deck.pulse.before (ht.trans (by norm_num))
  have n := HallOK.castle.size_pos.ne'
  simpa [smul_smul, n] using! p.conj 1 Hall.r

omit [HallOK] in
lemma step_end : ∃ e, ∀ {t}, 3 / 4 ≤ t → kit.step.Rest t e :=
  ⟨_, fun ht => ((frame.deck.pulse.after (le_trans (by norm_num) ht)).conj 1
    Hall.r).pre _ _⟩

lemma nice [Dates] [FarApart] {b : Base} (o : Occupied Hall.root Hall.R b) :
    kit.Nice (b.tube Hall.root.final) where
  toTiming := timing
  ready := o.ready
  hop := narrow (HallOK.hop.arena o)
  step := narrow (o.fast dayDive_good).1
  loop := (o.loop_arena frame.deck DayOK.width shallow_loop).1
  long := fun t _ hx => (o.loop_arena frame.deck DayOK.width shallow_loop).2 t 0 hx
  hop_start := HallOK.hop.before
  hop_end := HallOK.hop.after
  step_start := fun ht => (dive_start ht).pre _ _
  step_end := by
    obtain ⟨e, h⟩ := step_end
    have eq : kit.top = e := (h (t := 1) (by norm_num)).f
    rw [eq]
    exact @h
  loop_start := by
    intro δ t _ ht
    have r := short_replays.before δ (onLeft (ht.weaken tick) short_can.performs.min)
    rw [anchor_nil] at r
    exact r.pre _ _
  loop_end := by
    intro δ t _ ht
    have r := short_replays.after δ (onRight (ht.weaken tick) short_can.performs.min)
    rw [anchor_nil] at r
    exact r.pre _ _

end

/-! ## Deep launch -/

section
variable [Day] [Hall] [Play.Laws] [DayOK] [HallOK]

abbrev deepPlay := castlePre Hall.root dayTrack.whole

lemma path : dayTrack.Laws aperture scoreErr :=
  dayTrack_setup.laws

variable [FarApart]

lemma exterior (i) {x} (hx : 1 < ‖x‖) : gateMap i x = x := by
  change dayTrack.anchor i (castleMap Hall.root x) = x
  rw [HallOK.castle.pre.outside hx]
  exact path.exterior i hx

variable [Dates]

lemma wide_pause : schedWidth ≤ dayTrack.pause :=
  dayTrack_width.trans path.width_le

lemma deep_good : deepPlay.Good aperture scoreErr schedWidth
    ((depth * loom.turns ^ 3)⁻¹ * dn (-1.1)) univ :=
  (path.whole.time width_sched_pos dayTrack_width).pre HallOK.castle.pre

variable [Appointment] {T : Tube} {t : 𝓡}
open Appointment

variable (b : booking.Good kit T)
include b

omit [DayOK] [HallOK] [Dates] [FarApart] [Play.Laws] in
lemma short_good : (booking.M.play 0).Good aperture scoreErr schedWidth warpWidth univ :=
  b.good.arena.good zero_phase

lemma seam (t) (ht : ‖t - park‖ < schedWidth) : deepPlay.Same (booking.M.play 0) t :=
  deep_good.same_rest (short_good b)
    ((path.after ⟨park, le_rfl, ht.trans_le wide_pause⟩).pre _ _)
    ((b.park ht).play zero_phase)

lemma good : actual.Good aperture scoreErr schedWidth actualWidth univ := by
  have p := lt_min (short_good b).space_pos deep_good.space_pos
  exact (deep_good.space p (min_le_right ..)).cut
    ((short_good b).space p (min_le_left ..)) (seam b)

lemma early (h : Fringe schedWidth t park) : actual.Same deepPlay t :=
  Play.cut_left_near (seam b) (onLeft h width_sched_pos)

lemma late (h : Fringe schedWidth park t) : actual.Same (booking.M.play 0) t :=
  Play.cut_right_near (seam b) (onRight h width_sched_pos)

lemma start (ht : Fringe schedWidth t launch) : actual.Rest t (gateMap 0) := by
  have m := early b (ht.trans_le (Dates.launch_lt le_rfl).le)
  exact m.rest ((path.before (onLeft (ht.weaken wide_pause) path.pause_pos)).pre _ _)

lemma reached {i} (hi : i ≤ passes) (ht : ‖t - gate i‖ < schedWidth) :
    actual.Rest t (gateMap i) := by
  have m := early b ((Fringe.ball ht).trans_le (Dates.gate_le hi))
  exact m.rest ((path.at_gate hi (ht.trans_le wide_pause)).pre _ _)

lemma ending (ht : Fringe schedWidth tEnd t) : actual.Rest t id :=
  (late b (ht.of_le Dates.park_lt.le)).rest ((b.after ht).play zero_phase)

end

/-! ## Issuing the two signals

Put a switch just inside the rest at reset to separate the command
into two pieces, and an identical switch after launch as shutter.
-/

open Metric Program
variable {t : 𝓡}

abbrev delay := (power 211)⁻¹
abbrev pad := (power 212)⁻¹
abbrev level := e 211
abbrev res := (e 211)⁻¹

def switch (a : 𝓡) := cramp a delay

lemma delay_norm : ‖delay‖ = res := by rw [delay, norm_inv, pow_norm]

lemma switch_jet (a t) : JetBound (closedBall 0 res) (switch a) t 1 :=
  jet_cramp delay_norm.ge

section

omit [Scale] in
lemma res_pos : 0 < res := inv_pos.mpr (Real.exp_pos _)

variable [FarApart]

omit [Scale] in
lemma res_lt : res < schedWidth := by trop []
lemma pad_slim : ‖pad‖ < schedWidth := by unfold pad; trop [pow_norm 212]

lemma switch_stop : gap + delay < pad :=
  col_lt (pow_pos _).le (by unfold pad; trop [delay_norm, BufferedCylinder.norm_gap, pow_norm 212])

lemma pad_before {a} (ht : t ≤ a + pad) : Fringe schedWidth t a :=
  Fringe.of_le ht (.ball (by rw [add_sub_cancel_left]; exact pad_slim))

lemma pad_after {a} (ht : a - pad ≤ t) : Fringe schedWidth a t :=
  pad_before (sub_le_iff_le_add.mp ht)

lemma reset_collar [Day] [Dates] (l : tReset - pad ≤ t) (r : t ≤ tReset + pad + delay) :
    ‖t - gate h‖ < schedWidth := by
  rw [Dates.gate_mark]
  refine Fringe.close ((Fringe.of_le r ?_).trans (pad_before le_rfl)) (pad_after l) width_sched_pos
  right
  rw [add_sub_cancel_left, delay_norm]
  exact res_lt

end

variable [Day] [Hall] [Appointment] {T : Tube}
open Appointment

def pulseAfter : Wave 2 := fun t => switch (tReset + pad) t • actual.cmd t

def pulseBefore : Wave 2 := actual.cmd - pulseAfter

abbrev signal : Signal where
  launch := launch
  before := pulseBefore
  after := pulseAfter
  dip := booking.M.dip
  shutter := switch (launch + gap)

lemma after_zero (e : actual.cmd t = 0) : pulseAfter t = 0 := by rw [pulseAfter, e, smul_zero]

lemma before_zero (e : actual.cmd t = 0) : pulseBefore t = 0 := by
  rw [pulseBefore, Pi.sub_apply, e, after_zero e, sub_zero]

variable (b : booking.Good kit T)
include b

lemma payout : letI := signal; PaidOK := by
  let := signal
  have w := b.first.watch
  have r := w.ramps
  refine ⟨((r.rise.trans r.high).trans r.fall).trans r.low, r.turn, ?_, w.back_gap,
    fun ht => r.after ⟨ht.1, ht.2.trans r.lt.le⟩, ⟨_, r.one ⟨le_rfl, r.fall.le⟩⟩⟩
  exact r.lt.trans_le ((booking.A.mono
    (by simpa using Hyper.hsucc_le booking.A.pos) le_rfl).trans_eq b.stop)

variable [DayOK] [HallOK] [Dates] [FarApart] [Play.Laws]

lemma cmd_regular : Regular actual.cmd := (good b).regular_cmd

lemma cmd_jet (t) : JetBound (closedBall 0 res) actual.cmd t level := by
  have j := ((good b).time res_pos res_lt.le).jet_cmd t
  rwa [show res⁻¹ = level from inv_inv level] at j

lemma active_after : Active (tReset + pad) (tEnd - pad) pulseAfter level where
  reg := (cramp.reg _ _).smul (cmd_regular b)
  jet t := ((switch_jet _ t).smul (cmd_jet b t)).mono (one_mul _).le
  supp := by
    intro t ht
    refine ⟨lt_of_not_ge (fun l => ht ?_), lt_of_not_ge (fun r =>
      ht (after_zero (ending b (pad_after r)).cmd))⟩
    rw [pulseAfter, switch, cramp.left (pow_pos _) l, zero_smul]

lemma active_before : Active (launch + pad) (tReset - pad) pulseBefore level where
  reg := (cmd_regular b).sub (active_after b).reg
  jet t := ((cmd_jet b t).sub ((active_after b).jet t)).mono (max_self _).le
  supp := by
    intro t ht
    refine ⟨lt_of_not_ge (fun l => ht (before_zero (start b (pad_before l)).cmd)),
      lt_of_not_ge (fun r => ht ?_)⟩
    rcases le_total t (tReset + pad + delay) with e | e
    · exact before_zero (reached b DayOK.mark (reset_collar r e)).cmd
    · rw [pulseBefore, Pi.sub_apply, pulseAfter, switch,
        cramp.right (pow_pos _) e, one_smul, sub_self]

lemma signal_ok : letI := signal; SignalOK := by
  let := signal
  refine {
    launch_lo := Dates.launch_lo
    launch_hi := Dates.launch_hi
    head := active_before b
    tail := active_after b
    dip_bound := b.good.bounds
    dip_regular := b.good.regular_dip
    dip_jet := ?_
    dip_supp := fun h =>
      ⟨lt_of_not_ge (fun e => h (b.dip_front (.le (e.trans gap_lt_park.le)))),
       lt_of_not_ge (fun e => h (b.after
         (pad_after ((sub_le_sub_left gap_lt_pad.le _).trans e))).dip)⟩
    shutter_bound _ := ⟨cstep_nonneg _, cstep_le_one _⟩
    shutter_regular := cramp.reg _ _
    shutter_jet := switch_jet _
    shutter_mono := cramp.monotone (pow_pos _).le
    shutter_zero := fun e => cramp.left (pow_pos _) e
    shutter_one := fun e => cramp.right (pow_pos _) (by
      rw [add_assoc]
      exact (add_le_add le_rfl switch_stop.le).trans e)
  }
  exact fun t => (b.good.jet_dip t).mono_set (closedBall_subset_closedBall res_lt.le)

omit b

lemma appointment (h : ∀ T, kit.Nice T → booking.Good kit T) :
    letI := signal; ∃ _ : SignalOK, ∃ _ : PaidOK, AppointmentOK := by
  let := signal
  obtain ⟨_, d, e⟩ := Base.dummy _ HallOK.castle.large
  have b := h _ (nice ⟨HallOK.castle, d, e.le⟩)
  refine ⟨signal_ok b, payout b, ?_⟩
  exact {
    booked := fun g r => h _ (nice ⟨HallOK.castle, g, r⟩)
    good := good b
    early := early b
    late := late b
    start := start b
    reached := reached b
    endPlay := ending b
    outside := fun _ => exterior _
    launch := rfl
    cmd := sub_add_cancel actual.cmd pulseAfter
    dip := rfl
    dip_front := b.dip_front
  }

end Installation

end HarmonicTransfer.BufferedCylinder.Scheduling

namespace HarmonicTransfer.BufferedCylinder
open Analysis.AsymptoticField Asymptotic.Wind Excursion

public theorem theaterBudget : WStep (FarApart) (: TheaterBudget) := by
  have h : Earlier 1 (fun _ => AsymptoticSynthesis.cost) := fun _ _ _ => rfl
  filter_upwards [h.eventually_lt_B] with p hp
  intros
  exact ⟨Play.Budget.create hp.le (by trop []) (by trop []) (by trop []) le_rfl (Real.exp_pos _)⟩

public theorem datesOK [Play.API] : WStep (FarApart DayOK) (: Dates) := by
  filter_upwards
  intros
  exact Scheduling.Installation.dates

public theorem book [Play.API] [Sig.SymTheory] [DynamicTheory] [DriveTheory] :
    WStep (FarApart DayOK Dates HallOK) (Appointment Signal SignalOK PaidOK : AppointmentOK) := by
  filter_upwards
  intros
  obtain ⟨b, h⟩ := Scheduling.assemble Scheduling.Installation.timing
  let appt : Appointment := ⟨b⟩
  exact ⟨appt, Scheduling.Installation.signal, Scheduling.Installation.appointment h⟩

/-!
## Depth choice, Paper II

For the introductory matching result of Paper II (not e.g.
a larger construction for Paper IV). Emission comparisons
there can use the faded-in source; no depth target needed.
Here nevertheless we can demonstrate a very large depth, rather than take a single knot.
-/

public theorem intro_day [LaunchDepth.ColorAPI] :
    WStep (FarApart TheaterBudget) (Day : DayOK) := by
  filter_upwards with p
  intros
  have hp : 0 < p.K 600 := p.K_pos _
  have ha : 1 < Real.exp (p.S 216) := by tfast
  obtain ⟨t, law, width, passes, turns, -⟩ :=
    LaunchDepth.ColorAPI.build TheaterBudget.budget hp ha
  let day : Day := ⟨t, 0⟩
  refine ⟨day, law, width, turns.le, hp.trans_le passes.ge, ?_⟩
  change t.L.turns ^ t.L.passes ≤ _
  rw [turns, passes]
  tfast

end HarmonicTransfer.BufferedCylinder

end

end OAI.MathematicalPhysics.NavierStokes
