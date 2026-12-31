module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureColumns.PressureGeometryBills
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.Helm.Roster
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Cage.Display
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PressureCalendar.Chart

/-!
# Cleared stage assembly
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.Restart
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureColumns

open Analysis.AsymptoticField Set Cadence PressureLaw LocalProgram
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

-- As in the rest of this directory, grouping lemmas at common levels
-- of wiring prerequisites for simplicity (not minimizing dependencies).

open Relay

section
variable [Scale] [p : Params]
wvariable HarmonicTransfer.FarApart

/-!
## Horizontal chart fees

* Mixed-axis widths for the hat adapters.
* All-season stencil via the rough glass.
* Stationary direction rates and stability for steering.
-/

namespace Shade

abbrev err := Atlas.boost (-0.008)
abbrev slack := Atlas.boost 0.990

lemma slack_one : 1 ≤ slack := by tfast

lemma relayFit : relay.Seats 1 Stage.mixed :=
  (Axes.seats_hor (by tfast) (by tfast)).union (Axes.seats_ball (by tfast) (by tfast))

wvariable GridOK Calendar Routes BufferedCylinder.Dates Depth₁ Depth₂
  YardLaws Atlas.Premium VorticityClearance.Across WindingPlacement.ArcOK

variable {t : 𝓡} {x : AsymptoticVector3}

omit [BufferedCylinder.Dates] [WindingPlacement.ArcOK]

omit [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Cadence.Act] [GridOK] [Calendar]
    [Routes] [Depth₁] [WindingPlacement.Interlude] [Depth₂] [LaunchLabels.Address]
    [ReferenceMotion.Plate] [Atlas.Charts] [VorticityClearance.Cleared]
    [VorticityClearance.Rough] [Atlas.Premium] [VorticityPreparation.LaunchDepth.Cabinet]
    [Repinning.Base] [VorticityClearance.Across] in
lemma brightChart {R : Map} (hn : Atlas.Near R) (hx : x ∈ field) : bright.Chart R x err :=
  have nh := region8.isOpen.mem_nhds hx
  ⟨hn.reg.regAt nh, Filter.mem_of_superset nh hn.axial, (hn.jet _ hx).mono_set bright_window⟩

omit [GridOK] [Calendar] [Routes] [Depth₁] [Depth₂] [VorticityPreparation.LaunchDepth.Cabinet]
    [Repinning.Base] [VorticityClearance.Across] in
/-- Pull preserves the relay box even though its horizontal radius exceeds
the rough glass vertical resolution. -/
lemma relayPull (hx : x ∈ field) : PositiveOrderJetBound relay.cap pull x relay.cap :=
  (brightChart pull_near hx).preserves slack_one (Axes.seats_cap (by tfast) (by tfast)) (by tfast)

omit [GridOK] [Calendar] [Routes] [Depth₁] [Depth₂] [VorticityPreparation.LaunchDepth.Cabinet]
    [Repinning.Base] [VorticityClearance.Across] in
lemma relay_dir (hx : x ∈ ward)
    (vs : List AsymptoticVector3) (hn : vs ≠ []) (hv : ∀ v ∈ vs, v ∈ Stage.mixed) :
    (0, cds univ vs pull x) ∈ Relay.dirs 0 Relay.vert := by
  have h := (relayPull (ward_field hx)).maps vs (fun _ h => relayFit.sub le_rfl (hv _ h)) hn
  refine ⟨norm_zero.trans_le (Real.exp_pos _).le, ?_⟩
  intro j; split
  · subst j; exact h.2
  exact (norm_le_pi_norm ..).trans h.1

/-! ### Season -/

omit [Calendar] [Routes] [Depth₁] [WindingPlacement.Interlude] [Depth₂] [Material.Farm]
    [YardLaws] [LaunchLabels.Address] [ReferenceMotion.Plate] [Atlas.Charts]
    [VorticityClearance.Cleared] [VorticityClearance.Rough] [Atlas.Premium]
    [VorticityPreparation.LaunchDepth.Cabinet] [Repinning.Base] [VorticityClearance.Across] in
lemma relay_window : relay.cap ⊆ WindingPlacement.window Atlas.paperX Atlas.paperZ :=
  cap_window (by tfast) (by
    change Real.exp (-Relay.vert) ≤ _
    trop [Atlas.vega_lo, Atlas.vega_hi])

omit [Calendar] [Routes] [Depth₁] [Depth₂] [VorticityPreparation.LaunchDepth.Cabinet]
    [Repinning.Base] [VorticityClearance.Across] in
lemma ink (ht : t ∈ season) (hx : x ∈ field) :
    JetBound relay.cap (slice shade t) x 1 :=
  (written (packet.glass.paper (t, pull x) ⟨ht, pull_field.mapsTo hx⟩)
    relay_window).comp (relayPull hx)

omit [FarApart] [GridOK] [Calendar] [Routes] [Depth₁] [Depth₂] [YardLaws]
    [VorticityPreparation.LaunchDepth.Cabinet] [Repinning.Base] [VorticityClearance.Across] in
lemma rough_size (ht : t ∈ season) (hx : x ∈ field) :
    ‖MovingDomain.frame rough (t, x)‖ ≤ cost 811.2 :=
  (packet.glass.size _ ⟨ht, hx⟩).coarse

omit [GridOK] [Calendar] [Routes] [Depth₁] [Depth₂] in
lemma year_size (ht : t ∈ season) (hx : x ∈ field) :
    ‖MovingDomain.frame shade (t, x)‖ ≤ maximum := by
  rw [reframe ⟨ht, hx⟩]
  apply (norm_matMul_le ..).trans
  exact (mul_le_mul (rough_size ht (pull_field.mapsTo hx)) (pull_near.shear _ hx)
    (norm_nonneg _) (Real.exp_pos _).le).trans (by tfast)

lemma year : Stencil shade season ward relay maximum :=
  .create maximum_base season_term regular Subset.rfl (fun _ => chrono)
    (fun _ h => year_size h.1 h.2) region relay_region ward_field
    fun _ ht => ⟨_, fun _ hx => ink ht (ward_field hx)⟩

/-! ### Steering -/

variable (i : PressureLaw.Station)

omit [FarApart] [GridOK] [Calendar] [Routes] [Depth₁] [Depth₂]
    [VorticityPreparation.LaunchDepth.Cabinet] [Repinning.Base] [VorticityClearance.Across] in
lemma hub_reg : RegularOn (steer i) ward :=
  (((push_near.reg.jacobianWithin_univ region8.isOpen).mulVec (RegularOn.const _)).comp
    pull_near.reg pull_field.mapsTo).mono ward_field

omit [GridOK] [Calendar] [Routes] [Depth₁] [Depth₂] [VorticityPreparation.LaunchDepth.Cabinet]
    [Repinning.Base] [VorticityClearance.Across] in
lemma hub_horizontal (hx : x ∈ ward) : Horizontal (steer i x) :=
  vertical push_change push_near.axial (pull_field.mapsTo (ward_field hx)) (PressureLaw.fixed i)

wvariable Plots

omit [GridOK] [Calendar] [Routes] [Depth₁] [Depth₂] [VorticityPreparation.LaunchDepth.Cabinet]
    [Repinning.Base] [VorticityClearance.Across] in
lemma hub : Tab ((cloudy site).spatial ward) (fun y => steer i y - PressureLaw.fixed i) fine := by
  refine .of_cjet rfl ((hub_reg i).sub (.const _)) (Real.exp_pos _).le fun x hx _ => ?_
  have hk : 1 ≤ primary ^ 4 := by tfast
  have r := brightChart pull_near (ward_field hx)
  have s := brightChart push_near (pull_field.mapsTo (ward_field hx))
  have j : JetBound bright.cap (fun y => steer i y - PressureLaw.fixed i) x (err / bright.x) :=
    (s.column (by tfast) (by tfast) (fixed_unit i).le rfl).comp (r.same (by tfast))
  exact (j.mono_set ((cloud.lit x).sub hk)).mono (by tfast)

end Shade

/-!
## Cleared pressure stages

The same motion and low loop serve desk probes up to either endpoint
(handoff or final). All collar rates use the shade stencils. The
early gain is through handoff. On the tail collar,
after onset, `Shade.extra` pays for the mixed late rate and movement
everywhere, also the stronger pose on active A lanes.
-/

namespace Stages
open Shade

wvariable GridOK Calendar Routes BufferedCylinder.Dates Depth₁ Depth₂

variable {e : 𝓡}

abbrev window := Icc tailI finish

omit [FarApart] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Cadence.Act] [GridOK]
    [Calendar] [Routes] [BufferedCylinder.Dates] [Depth₁] [WindingPlacement.Interlude] [Depth₂] in
lemma last : finish ∈ window := right_mem_Icc.mpr tail_wide.2
omit [FarApart] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Cadence.Act] [GridOK]
    [Calendar] [Routes] [BufferedCylinder.Dates] [Depth₁] [WindingPlacement.Interlude] [Depth₂] in
lemma left : tailI ∈ window := left_mem_Icc.mpr tail_wide.2

omit [Depth₁] [WindingPlacement.Interlude] [Depth₂] in
lemma lowAfter : play.span ⊆ after := low_later.trans later_after

lemma softHours : Hours play.span (fun _ => play.step) :=
  fun _ ht _ hx => low_fits ht hx

lemma cheap (t) (ht : t ∈ play.span) : tint t ≤ Real.exp (p.S 207) :=
  (tint_deep (low_deep ht)).trans_le (by tfast)

wvariable YardLaws Atlas.Premium VorticityClearance.Across WindingPlacement.ArcOK Plots

abbrev desk (e : 𝓡) : Desk := ⟨⟨entry, e⟩, ward, yard 7.4⟩

def stage (e : 𝓡) : Stage := ⟨site, shadow, play, weight, desk e, rough, pull⟩

abbrev final := stage finish

omit [Depth₁] [Depth₂] [WindingPlacement.ArcOK] in
lemma seasonRun (h : e ∈ window) : Run shade season (stage e).all :=
  ⟨season_board,
   regular.mono (season_board.openU.prod region) season_pad,
   .rfl, (Icc_subset_Icc_right h.2).trans full_season,
   ⟨entry_lt_onset.le.trans tail_later.1, h.1⟩, ordConnected_Icc⟩

omit [WindingPlacement.ArcOK] in
lemma seasonJob (h : e ∈ window) :
    Job shade season (Drum.space (stage e).all Stage.high ∅ 0) maximum :=
  .of_stencil (seasonRun h) rfl hours_space year (seasonRun h).span (fun _ => highSeats)

omit [Depth₁] [Depth₂] [WindingPlacement.ArcOK] in
lemma chart (h : e ∈ window) : (stage e).Chart where
  openW := region.isOpen
  reg := rough_regular.reg.mono season_pad
  unit _ hq := VorticityClearance.Across.run.euler.move.vol _ (season_pad hq)
  small _ hq := (rough_size ((seasonRun h).span hq.1) (ward_field hq.2)).trans (by tfast)
  agree _ _ := rfl
  hat := pull_bij
  preimage _ h := inverse.right (ward_field h.1) ▸ Plots.border_range.inside
    (yard_mono (by norm_num) (push_yard (r := 7.4) (by norm_num) h.2))
  map := pull_near.reg.mono ward_field
  rate _ := relay_dir

omit [WindingPlacement.ArcOK] in
lemma ok (h : e ∈ window) : (stage e).OK where
  venue := site_ok
  board := season_board
  span := (seasonRun h).span
  launch := entry_lt_onset
  wake := wake
  leave := rfl
  curtain := h.1
  width := rfl
  short _ := (seasonRun h).short
  thick _ hx _ hz := YardLaws.add hx
    (le_trans (b := (cost 812.2)⁻¹) hz (by tfast))
  vie := (seasonRun h).vie
  rate := (seasonJob h).rate (by tfast)
  support := holds Subset.rfl
  chart := chart h
  weight t _ := weight_mem t
  gain := ⟨(cost 520)⁻¹, by tfast, by tfast,
    fun _ ht _ hs _ hx => gain ht hs (ward_field hx)⟩

omit [Depth₁] [Depth₂] [WindingPlacement.ArcOK] in
lemma laterRun : Run shade season later :=
  (seasonRun last).restrict (Icc_subset_Icc_left entry_lt_onset.le) tail_later ordConnected_Icc

wvariable Atlas.Poster

lemma lateJob : Job shade season final.highLate secondary :=
  .of_stencil laterRun rfl hours_space extra.outer later_after (fun _ => mixed)

lemma poseJob : Job shade season (final.pose final.late) secondary :=
  ⟨laterRun, secondary_base, rfl, hours_space,
    fun _ ht _ => extra.tested pose (later_after ht)⟩

lemma softJob : Job shade season final.soft secondary :=
  .of_stencil (laterRun.restrict low_later tail_low ordConnected_Icc) rfl
    softHours extra.outer lowAfter (fun _ => Axes.seats_empty)

wvariable FinalInsertion.Collars

lemma whole [Geo.CollarTheory] (day : ClearDay site clear) : final.Whole clear where
  toOK := ok last
  end_eq := rfl
  collar := high_season
  closed := activeA_closed
  clear := day
  agrees _ _ := rfl
  late_rate := lateJob.rate (by tfast)
  late_move := extra.outer.move later_after hours_space mixed
  pose := poseJob.rate (by tfast)
  soft := softJob.rate (by tfast)
  soft_move := extra.outer.move lowAfter softHours Axes.seats_empty
  cheap _ h := (softJob.strain cheap).norm ⟨softJob.span h.1, h.2⟩ h.1

end Stages
end

/-! ### Desk designation -/

namespace Stages
open Shade LeadingFrame

variable [Scale] [p : Params]
wvariable Helm.Fitted

lemma across_eq : across = desk finish := by
  change Desk.mk ⟨Helm.deck.start,
    Helm.deck.stop⟩ Helm.deck.W Helm.deck.core = _
  rw [Helm.Fitted.start, Helm.Fitted.stop, Helm.Fitted.W, Helm.Fitted.core]

lemma here_eq : here = rough := Helm.Fitted.CY

wvariable HarmonicTransfer.FarApart GridOK Calendar Routes BufferedCylinder.Dates Depth₁ Depth₂ Plots
  LaunchLabels.Address Atlas.Poster FinalInsertion.Collars

omit [Depth₁] [Depth₂] [VorticityClearance.Cleared] [Atlas.Poster] in
lemma front_eq :
    letI := office
    letI := clock
    letI := floor
    front = final := by unfold front; rw [across_eq, here_eq]; rfl

end Stages

open Stages

theorem permit [Geo.CollarTheory] :
    WStep (YardLaws ReferenceMotion.Plate.Static ReferenceMotion.Plate.Room
        VorticityClearance.Across Atlas.Premium Atlas.Poster WindingPlacement.ArcOK Depth₁
        Depth₂ Designation Helm.Fitted LocalProgram.Compare) (: Permission) := by
  filter_upwards
  intros
  obtain ⟨rfl, rfl, rfl⟩ := (inferInstance : Designation)
  let := clock
  let := floor
  let := office
  constructor
  · rfl
  · rw [front_eq]; exact whole Compare.matchup.clear
  · change Stage.OK { front with desk.stop := tailI }
    rw [front_eq]
    exact ok left
  · rw [front_eq]; exact poseJob.position
  · rw [front_eq]; exact lateJob.position
  · rw [front_eq]; exact softJob.position
  · rw [front_eq]
    exact fun _ h => Shade.space (Shade.season_pad ⟨full_season h.1, h.2⟩)

/-!
## Clearance for cleared stages

On hats through the season. For the aft times of the virtual path,
the room seal: before T₁ parking by the absolute position bound;
after parking by the rough-plate buffer (in the seen yard).
-/

open Guard IV

section
variable [Scale] [p : Params]

wvariable HarmonicTransfer.FarApart GridOK Calendar Routes BufferedCylinder.Dates Depth₁ Depth₂

variable {t : 𝓡} {x : AsymptoticVector3}
open Shade

omit [FarApart] [BufferedCylinder.Dates] [Depth₁] [WindingPlacement.Interlude] [Depth₂] in
lemma entry_lo : 0.28 < entry := Calendar.two.margin Atlas.nodeV_le entry_season.2

omit [FarApart] [BufferedCylinder.Dates] [Depth₁] [WindingPlacement.Interlude] [Depth₂] in
lemma dSpan_times : full ⊆ dSpan :=
  Icc_subset_Icc_left ((show dStart < 0.28 by norm_num [dStart]).trans entry_lo).le

wvariable YardLaws Atlas.Premium VorticityClearance.Across
  WindingPlacement.ArcOK ReferenceMotion.Plate.Static ReferenceMotion.Plate.Room

omit [Calendar] [BufferedCylinder.Dates] [Depth₁] [YardLaws] [WindingPlacement.ArcOK] in
lemma safe (ht : t ∈ season) (hx : x ∈ ward) : PressureCalendar.ClearAt t (rough (t, x)) :=
  have space := rough_space (q := (t, x)) ⟨ht, ward_field hx⟩
  ⟨space.unit, fun c => space.room ⟨ht.1, Or.inl c.1⟩⟩

wvariable Cage.Hours Cage.Security

omit [Depth₁] [YardLaws] [WindingPlacement.ArcOK] [ReferenceMotion.Plate.Static]

omit [Rooms] [Cage.Security] in
lemma secure (ht : t ∈ full) (hx : x ∈ ward) : Cage.Secure t (rough (t, x)) := by
  have a : (t, x) ∈ pad := ⟨full_season ht, ward_field hx⟩
  rcases le_total t BufferedCylinder.Day.park with p | p
  · exact Or.inl ⟨p, VorticityClearance.Across.run.size _ a⟩
  · exact Or.inr ⟨Cage.Hours.launch_park.le.trans p,
      seen a (after_J (later_after ⟨Cage.Hours.parking.le.trans p, ht.2⟩))⟩

lemma sealedAmt (ht : t ∈ full) (hx : x ∈ ward) : 0.9 ≤ Rooms.d t (rough (t, x)) :=
  le_trans (by norm_num) ((secure ht hx).inside (dSpan_times ht)).2

end

theorem clearance :
    WStep (YardLaws ReferenceMotion.Plate.Static ReferenceMotion.Plate.Room
        VorticityClearance.Across Atlas.Premium WindingPlacement.ArcOK Depth₁ Depth₂ Designation
        Helm.Fitted) (: PressureCalendar.Clears) := by
  filter_upwards
  intros
  obtain ⟨rfl, rfl, rfl⟩ := (inferInstance : Designation)
  let := clock
  constructor
  · rw [across_eq, here_eq]
    exact fun _ ht _ => safe (full_season ht)
  · rw [across_eq]
    exact entry_lo.le.trans' (by norm_num)
  · exact Helm.Fitted.stop
  · exact fun t _ => (weight_mem t).1

open ChamberPackets.VX Theater

theorem chart :
    WStep (HarmonicTransfer.FarApart GridOK Calendar Routes BufferedCylinder.Dates Depth₁ Depth₂
      YardLaws ReferenceMotion.Plate.Static ReferenceMotion.Plate.Room
        VorticityClearance.Across Atlas.Premium WindingPlacement.ArcOK
      Helm.Fitted Cage.Hours Cage.Security PressureCalendar.Dates)
        (: PressureCalendar.ClearsChart) := by
  filter_upwards
  intros
  have sub : scene.aft ⊆ full := by
    have s : scene.aft ⊆ across.span := Icc_subset_Icc_left PressureCalendar.Dates.start
    rw [across_eq] at s
    exact s
  refine ⟨sub.trans dSpan_times, ?_⟩
  rw [here_eq, show scene.g.W = ward from Helm.Fitted.W]
  exact fun _ ht _ => sealedAmt (sub ht)

end PressureFeedback.PressureColumns

end

end OAI.MathematicalPhysics.NavierStokes
