module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.TipLink
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Thread
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Addendum
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HyperfiniteJoining.ReelTheory
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.ProgramGauge
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HyperfiniteJoining.Splice
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Proof
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Deep.DeepFilm
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.BufferedCylinder.Session

open Analysis.AsymptoticField Day Appointment Deep HyperfiniteJoining Set
open Program (Percent)
open Tip.Season (Test tiny_bound zero_bound vertical horizontal)
open scoped FastCol

/-! ## Set the stage -/

section
variable [Scale] [p : Params] [Tip.Rigging] [Percent] [Day] [Hall] [Flight] [Appointment]

/-- Stress dial for the actual excursion. -/
def dial (σ : 𝓡) : Dial := ⟨1, σ, Percent.frac * σ⟩

variable (s : Tip.Season)

/-- What the shallow solution starts with at the tip seam. -/
def note (σ : 𝓡) := readStraight (s.output σ)

/-- The whole shallow solution, prior to replacing the first loop. -/
def reel : Vortex :=
  fun q => booking.M.raw (dial q.2) RTtube (note s q.2) q.1

/-- Its compact packet, in cylinder coordinates. -/
def seed (σ : 𝓡) :=
  booking.launchWire kit (dial σ) RTtube (note s σ)

/-- The deep solution using this packet. -/
def film : Film := ⟨fun σ => (seed s σ).thread σ⟩

end

section
variable [Scale] [p : Params]

lemma norm_stressRadius : ‖stressRadius‖ = Tip.seasonRadius := norm_cpowN _

variable [Percent]

lemma dial_ok [FarApart] {σ} (hσ : ‖σ‖ ≤ Tip.seasonRadius) : (dial σ).OK := by
  have h : ‖σ‖ ≤ dn (-1e5) := hσ.trans (by tfast)
  refine ⟨?_, h, ?_⟩
  · change ‖(1:𝓡)‖ ≤ _
    tfast
  · exact um_mul_left Percent.bound h

omit p in
lemma dial_plot {σ} (hσ : Disc σ) : Dial.Plot (dial ∘ σ) :=
  ⟨Disc.const _, hσ, (Disc.const _).mul hσ⟩

private lemma dials [FarApart] [Tip.Rigging] {s σ} (h : Test s σ) (z) (hz : ‖z‖ < 1) :
    (dial (σ z)).OK :=
  dial_ok (h.bound z hz)

end

/-! ## From the tip to the cylinder -/

section
wvariable Tip.Tuned

private lemma notes {s σ} (h : Test s σ) :
    Straight.Plot (fun z => note (s z) (σ z)) :=
  readStraight_plot (Tip.Tuned.send_plot (h.plot.input h.stress h.bound) h.plot.trim
    (fun z hz => (h.valid z hz).run _ (h.bound z hz)))

wvariable Tip.Marked FlightOK

lemma note_good {s} (hs : Tip.Season.Valid s) {σ} (hσ : ‖σ‖ ≤ Tip.seasonRadius) :
    (note s σ).Good RTtube :=
  FlightOK.good (Tip.send_ready (hs.run σ hσ))

private lemma notes_good {s σ} (h : Test s σ) (z) (hz : ‖z‖ < 1) :
    (note (s z) (σ z)).Good RTtube :=
  note_good (h.valid z hz) (h.bound z hz)

end

/-! ## Replace the first loop -/

section
wvariable FarApart Tip.Tuned Tip.Marked FlightOK AppointmentOK Percent
variable [PhysicalTheory] [DynamicTheory] [DriveTheory]

lemma seed_good {s} (hs : Tip.Season.Valid s) {σ} (hσ : ‖σ‖ ≤ Tip.seasonRadius) :
    (seed s σ).Good RTtube :=
  booked.good_wire (dial_ok hσ) (note_good hs hσ)

private lemma seeds {s σ} (h : Test s σ) :
    Wire.Plot (fun z => seed (s z) (σ z)) :=
  plot_wire (T := fun _ => RTtube)
    (fun _ _ => rfl) (fun _ _ => booked) (dials h) (notes_good h) (dial_plot h.stress) (notes h)

wvariable HallOK

lemma seed_reads [Deep.API] {s} (hs : Tip.Season.Valid s) {σ} (hσ : ‖σ‖ ≤ Tip.seasonRadius) :
    kit.Boundary (seed s σ) (((seed s σ).thread σ).read hub) :=
  Thread.thread_reads FlightOK.occupied (seed_good hs hσ) (hσ.trans_eq norm_stressRadius.symm)

wvariable DayOK Dates
variable [Deep.Theory] [NearlyInternal.ColKernelTheory] [HarmCol]

/-- Launch the deep solution. Planarity is needed here; it is proved
by aliasing at tiny interaction clock, not by controlling accumulated
motion for an actual-repeat excursion. -/
lemma film_runs {s} (hs : Tip.Season.Valid s) : (film s).Runs := by
  apply Deep.runs
  have v := vertical hs
  refine Thread.launch FlightOK.occupied (seeds v) (fun _ hz => seed_good hs (v.bound _ hz)) ?_
  intro z hz
  have h := v.bound _ hz
  apply booked.planar_wire (dial_ok h) (note_good hs h) _ (norm_one (α := 𝓡)).le
  apply kit_alias
  intro w hw
  rw [← norm_stressRadius] at h
  exact ⟨_, Thread.thread_ok FlightOK.occupied hw h, Thread.thread_reads FlightOK.occupied hw h⟩

private lemma film_glow {s} (hp : Tip.Season.Plot s) (v : ∀ z, ‖z‖ < 1 → (s z).Valid) :
    Glow (stage launch park) (fun z => (film (s z)).layer) := by
  apply API.glow (fun z hz => film_runs (v z hz))
  intro σ hσ
  exact Thread.thread_plot (seeds (horizontal hp v hσ)) (Disc.const _)

/-- Comparison at actual clock. -/
private lemma at_park {s} (hs : Tip.Season.Valid s) {σ} (hσ : ‖σ‖ < Slot.tiny) :
    (film s).layer (park, σ) = reel s (park, σ) :=
  have h := tiny_bound hσ
  (film_runs hs).match_park booked (note_good hs h) (dial_ok h) rfl hσ rfl
    (seed_reads hs h)

end

/-! ## The shallow tail -/

section

open Metric

section

variable [Scale] [p : Params]

abbrev fee := Real.exp (p.B 262)

variable [Day] [Dates]

lemma length : ‖tEnd - park‖ = 1 := by
  refine um_eq norm_end_sub ?_
  rw [sub_sub_sub_cancel_left]
  exact um_symm_lt Dates.near

lemma end_stage_subset [FarApart] : stage park tEnd ⊆ dates := by
  have h : (0 : 𝓡) ≤ TwoRegionControl.tReset := by norm_num [TwoRegionControl.tReset]
  rintro t ⟨x, ⟨hx,xle⟩, ht⟩
  change ‖t - x‖ < Slot.tiny at ht
  have h1 : ‖tEnd‖ = 1 := by
    rw [show tEnd = 37/100 by norm_num [tEnd]]
    tfast
  exact um_transfer ((norm_mono ((h.trans Dates.reset_le).trans hx) xle).trans_eq h1)
    ht.le (by tfast)

end

section
wvariable AppointmentOK

lemma command_eq [FarApart] : EqOn command (booking.M.play 0).prog (stage park tEnd) := by
  intro t ht
  have e : Fringe schedWidth park t :=
    fringe_Ici (thicken_mono (by tfast) Icc_subset_Ici_self ht)
  unfold command
  rw [AppointmentOK.cmd, (AppointmentOK.late e).cmd]
  rfl

lemma cmdOK [HarmCol] :
    Command (stage park tEnd) command := by
  unfold command
  rw [AppointmentOK.cmd]
  exact .ceval AppointmentOK.good.regular_cmd

variable [Percent]

lemma stress (t σ) : σ * gamma t = booking.M.stress (dial σ) t := by
  simp only [gamma, Motif.stress, dial, AppointmentOK.dip]
  ring

end

section
wvariable FarApart Tip.Tuned Tip.Marked FlightOK AppointmentOK Percent
variable [PhysicalTheory] [DynamicTheory] [DriveTheory]

private lemma seam {s} (hs : Tip.Season.Valid s) {σ} (hσ : ‖σ‖ < Slot.tiny) :
    reel s (tEnd, σ) = (s.output σ).raw :=
  have h := tiny_bound hσ
  funext fun x => booked.raw_end (dial_ok h) (note_good hs h) x

wvariable Dates

variable [NearlyInternal.ColKernelTheory] [HarmCol]

private lemma scene {s} (hs : Tip.Season.Valid s) {σ} (hσ : ‖σ‖ ≤ Tip.seasonRadius) :
    HyperfiniteJoining.Scene (stage park tEnd) command (fun _ => 1) (fun t => σ * gamma t)
      fee sight (fun t => reel s (t,σ)) := by
  let f := booking.M.raw (dial σ) RTtube (note s σ)
  change HyperfiniteJoining.Scene _ _ _ _ _ _ f
  let out := booked.good.output (dial_ok hσ) (note_good hs hσ)
  have pic := out.picture
  have sub := end_stage_subset
  refine
    { isOpen := isOpen_stage, large := by tfast
      reg := pic.reg.mono (prod_mono sub le_rfl)
      confined := fun t ht => out.confined t (sub ht)
      jet := ?_
      safe := ?_
      div := fun t ht => (pic.window t (sub ht)).div
      shader := ?_
      far := ?_ }
  · intro t ht x
    exact (out.jet (sub ht) x).mono_set (closedBall_subset_closedBall (by tfast)) |>.mono (by tfast)
  · intro t ht x hx
    exact le_trans (by tfast) ((pic.window t (sub ht)).safe x hx)
  · intro t ht
    rw [command_eq ht, stress]
    exact pic.eqn t (sub ht)
  · intro t ht x hx
    exact (out.far_jet (sub ht) hx).mono_set
      (closedBall_subset_closedBall (by tfast)) |>.mono (by tfast)

omit [PhysicalTheory] [HarmCol] [NearlyInternal.ColKernelTheory] in
private lemma frame_plot {s σ} (h : Test s σ) {t} (ht : t ∈ stage park tEnd) :
    Frame.Plot RTtube
      (fun z => booking.M.frame (dial (σ z)) RTtube (note (s z) (σ z)) t) :=
  plot_frame (T := fun _ => RTtube)
    (fun _ _ => rfl) (fun _ _ => booked.good)
    (dials h) (notes_good h) (dial_plot h.stress) (notes h) (end_stage_subset ht)

private lemma to_reel {s} (hs : Tip.Season.Valid s) :
    HyperfiniteJoining.Reel (stage park tEnd) command gamma fee (reel s) := by
  refine ⟨by tfast, cmdOK, fun σ h => scene hs (h.le.trans (by tfast)), ?_⟩
  intro t ht x a ha
  refine Tip.Season.restrict hs (r := dn (-501)) (f := fun s σ => reel s (t, σ) x)
    (ha.trans_le (by tfast)) ?_
  intro s σ h b hb
  refine (plot_raw_small (frame_plot h ht) hb.le x).congr fun z _ => ?_
  rw [mul_comm z b]
  rfl

private lemma shallow {s} (hs : Tip.Season.Valid s) :
    Ambient (stage park tEnd) command gamma fee Deep.delta 1 (reel s) := by
  have o : ‖(0:𝓡)‖ ≤ Tip.seasonRadius := zero_bound
  have h := note_good hs o
  have g := booked.good
  apply (to_reel hs).ambient (by tfast) Dates.park_lt (by rw [length]; tfast)
  · have r := (g.room (dial_ok o) h).mono end_stage_subset
    refine ((r.shrink (by tfast)).weaken (by tfast)).congr ?_ command_eq
    intro t ht
    unfold Vortex.current
    rw [command_eq ht]
    rfl
  · intro t ht x hx
    exact ((g.output (dial_ok o) h).far_jet (end_stage_subset ht) hx).norm.trans
      (by tfast)

private lemma reel_glow {s} (hp : Tip.Season.Plot s) (v : ∀ z, ‖z‖ < 1 → (s z).Valid) :
    Glow (stage park tEnd) (reel ∘ s) := by
  apply Reel.glow (fun z hz => ⟨_, _, (shallow (v z hz)).toHarvest⟩)
  rintro ⟨t, σ⟩ ht x hx
  have h := mem_scope.mp ht
  exact plot_far (frame_plot (horizontal hp v h.2) h.1) hx

end
end

/-! ## Splice the film and the reel -/

section
wvariable Day Hall Flight Tip.Rigging Appointment Percent

abbrev spliceTale : Tale where
  layer s := splice park (film s).layer (reel s)

/-- Record both pieces of the launch. -/
class Archive [Tale] : Prop where
  early {s} : Tip.Season.Valid s →
    EqOn (Tale.layer s) (film s).layer (scope (stage launch park))
  late {s} : Tip.Season.Valid s →
    EqOn (Tale.layer s) (reel s) (scope (stage park tEnd))

end

section
variable [Scale] [p : Params] [Day] [FarApart]

private lemma front {a t} (ht : t ∈ stage a park) : Fringe schedWidth t park :=
  fringe_Iic (thicken_mono (by tfast) Icc_subset_Iic_self ht)

end

variable [Deep.Theory] [PhysicalTheory] [DynamicTheory] [DriveTheory] [HarmCol]
  [NearlyInternal.ColKernelTheory]

theorem finale :
    WStep (FarApart Tip.Tuned Tip.Marked HallOK FlightOK AppointmentOK Percent
        DayOK Dates)
      (Tale TaleLaw Pieces : Archive) := by
  filter_upwards
  intros
  let := spliceTale
  have lp : launch ≤ park := (Dates.launch_lt le_rfl).le
  have ni : NearlyInternalOn gamma (stage park park) :=
    (NearlyInternalOn.const (1 : 𝓡)).congr (fun _ ht => gamma_front (front ht))
  have cmd : EqOn dayTrack.whole.prog command (stage launch park) :=
    fun _ ht => (cmd_front (front ht)).symm
  have cost := expense_bound 0
  have start {s} (hs : Tip.Season.Valid s) :=
    ((film_runs hs).full.congr cmd
      (fun _ ht => (gamma_front (front ht)).symm)
      (fun _ _ => rfl)).splice (shallow hs) lp Dates.park_lt.le (cost.trans (by tfast))
        (by tfast) (by tfast) ni (fun _ => at_park hs)
  refine ⟨spliceTale, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩,
    fun hs => (start hs).2.1, fun hs => (start hs).2.2⟩
  · intro s hs
    rw [AppointmentOK.launch]
    apply (start hs).1.weaken _ (by tfast)
    exact (mul_le_mul_of_nonneg_right cost (Real.exp_pos _).le).trans (by tfast)
  · intro s hs σ h
    exact ((start hs).2.2 (mem_scope.mpr ⟨right_mem_stage Dates.park_lt.le, h⟩)).trans
      (seam hs h)
  · intro s hp v
    rw [AppointmentOK.launch]
    exact (film_glow hp v).splice (reel_glow hp v) lp Dates.park_lt.le
  · intro s hs
    exact ((shallow hs).congr (eqOn_refl ..) (eqOn_refl ..) (start hs).2.2.symm).weaken
      (by tfast) (by tfast)
  · intro s hs
    exact (film_runs hs).whole.congr (start hs).2.1.symm cmd

end HarmonicTransfer.BufferedCylinder.Session

end

end OAI.MathematicalPhysics.NavierStokes
