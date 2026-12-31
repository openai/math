module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Yard
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Hours
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Prices
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalProgram.Office
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureColumns.PressureGeometryWorkshop
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Premium
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.ApertureScript
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Premium
public import OAI.Analysis.AsymptoticField.IncidentVelocity

/-!
# Pressure schedule; designation; the smooth trajectory
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PressureColumns

open Analysis.AsymptoticField Set Cadence PressureLaw LocalProgram
open scoped FastCol Matrix Matrix.Norms.Elementwise Quick

-- As in the rest of this directory, grouping lemmas at common levels
-- of wiring prerequisites for simplicity (not minimizing dependencies).

/-!
## Schedule for the pressure office

Season (screen V), after (collared tail B), high (collared tail H).
`pulse` uses the larger low width through the deep region of V;
this includes through the pressure tail handoff near 0.30.
Thus the required temporal fees (even the low soft ones)
fit through this schedule. Pulse widths are stable and the
collars persist at these widths.
-/

section

open Ports

variable [Scale] [p : Params]

variable {i : ℕ} {t s x : 𝓡}

wvariable HarmonicTransfer.BufferedCylinder.Day HarmonicTransfer.BufferedCylinder.Hall

/- The two collars for late prices. -/
abbrev after := ReferenceMotion.common nodeB
abbrev high := ReferenceMotion.common nodeH

/-- Start of pressure low loop; this and the endpoint `tailI`
meet the timing requests of the Roll program. -/
abbrev onset := t1.gate nodeB

lemma high_rep : OpenRep high := Ports.hours_openRep.inter (LaunchDepth.Track.open_suffixBand t1 _)
lemma ord_high : high.OrdConnected := hours_ord.inter (LaunchDepth.Track.ord_suffixBand t1 _)
lemma ord_after : after.OrdConnected := hours_ord.inter (LaunchDepth.Track.ord_suffixBand t1 _)

wvariable HarmonicTransfer.BufferedCylinder.Dates HarmonicTransfer.FarApart

lemma hand_gate (hx : ‖x‖ ≤ 1) : ‖hand x - t1.gate nodeH‖ < collar := by
  rw [show t1.gate nodeH = 0.30 from HarmonicTransfer.BufferedCylinder.Dates.gate_mark]
  exact (hand_near hx).trans_lt (by tfast)

lemma hand_high (hx : ‖x‖ ≤ 1) : hand x ∈ high :=
  ⟨Icc_subset_hours ⟨(hand_pos hx).le, (hand_lt_finish hx).le⟩,
    _, le_rfl, hand_gate hx⟩

omit [HarmonicTransfer.FarApart] in
lemma finish_high : finish ∈ high := by
  have eq : t1.gate nodeH = 0.30 := HarmonicTransfer.BufferedCylinder.Dates.gate_mark
  exact ⟨last_mem_hours, subset_thicken (Real.exp_pos _)
    (eq.trans_le (le_trans (by norm_num) HarmonicTransfer.Slot.one_lt_last.le))⟩

omit [HarmonicTransfer.BufferedCylinder.Day] [HarmonicTransfer.BufferedCylinder.Hall]
  [HarmonicTransfer.BufferedCylinder.Dates] [HarmonicTransfer.FarApart] in
lemma tail_wide : tailI ∈ wide :=
  hand_wide (by norm_num) (by rw [norm_neg, norm_one])

lemma strip_high : strip ⊆ high :=
  ord_high.out (hand_high (by rw [norm_neg, norm_ofNat_col])) finish_high

lemma wide_high : wide ⊆ high :=
  ord_high.out (hand_high (by rw [norm_neg, norm_ofNat_col])) finish_high

lemma tail_high : tailI ∈ high := wide_high tail_wide

variable [Encore] [Cadence.Act] [GridOK]

omit [HarmonicTransfer.BufferedCylinder.Dates] [HarmonicTransfer.FarApart] in
lemma B_le : nodeB ≤ t1.m := GridOK.b.lt.le
omit [HarmonicTransfer.BufferedCylinder.Dates] [HarmonicTransfer.FarApart] in
lemma H_le : nodeH ≤ t1.m := GridOK.h.lt.le

variable [Routes]

omit [HarmonicTransfer.BufferedCylinder.Dates] [HarmonicTransfer.FarApart] in
lemma high_after : high ⊆ after := fun _ ht =>
  ⟨ht.1, Routes.routes₁.suffix_anti GridOK.bh.le H_le ht.2⟩

omit [HarmonicTransfer.FarApart] in
lemma finish_after : finish ∈ after := high_after finish_high

omit [HarmonicTransfer.BufferedCylinder.Dates] [HarmonicTransfer.FarApart] in
lemma onset_lt (ht : t ∈ high) : onset < t :=
  lt_of_not_ge fun le => disjoint_left.mp (Routes.routes₁.disjoint GridOK.bh H_le)
    (subset_thicken (Real.exp_pos _) le) ht.2

lemma wake : onset < hand (-12) := onset_lt (hand_high (by rw [norm_neg, norm_ofNat_col]))

variable [Calendar] [Depth₁] [WindingPlacement.Interlude]

/-- Year collar. -/
abbrev season := LaunchDepth.Track.screen t2 nodeV
abbrev entry := t2.start nodeV
abbrev depth := Atlas.depth nodeV
abbrev deep := Atlas.deep nodeV

/-- For early stability; depth declines toward evening. -/
def weight (t : 𝓡) : ℝ := d₂ true nodeV t ^ (1.3 : ℝ)

omit [HarmonicTransfer.BufferedCylinder.Dates] [HarmonicTransfer.FarApart] [GridOK] [Routes]
    [Calendar] [Depth₁] [WindingPlacement.Interlude] in
lemma open_season : IsOpen season := (LaunchDepth.Track.open_screen t2 _).isOpen
omit [HarmonicTransfer.BufferedCylinder.Dates] [HarmonicTransfer.FarApart] [GridOK] [Routes]
    [Calendar] [Depth₁] [WindingPlacement.Interlude] in
lemma ord_season : season.OrdConnected := LaunchDepth.Track.ord_screen t2 _
omit [HarmonicTransfer.BufferedCylinder.Dates] [HarmonicTransfer.FarApart] [Depth₁]
    [WindingPlacement.Interlude] in
lemma entry_season : entry ∈ season := Atlas.start_screen Atlas.nodeV_le
omit [HarmonicTransfer.BufferedCylinder.Dates] [HarmonicTransfer.FarApart] [GridOK] [Routes]
    [Calendar] [Depth₁] [WindingPlacement.Interlude] in
lemma season_hours : season ⊆ hours := inter_subset_left

omit [HarmonicTransfer.BufferedCylinder.Dates] [HarmonicTransfer.FarApart] [Routes] [Calendar]
    [Depth₁] [WindingPlacement.Interlude] in
lemma J_season : Atlas.J ⊆ season := Atlas.J_screen Atlas.nodeV_le

omit [Calendar] [Depth₁] [WindingPlacement.Interlude]
    [HarmonicTransfer.BufferedCylinder.Dates] [HarmonicTransfer.FarApart] [Routes] in
lemma after_J : after ⊆ Atlas.J := fun _ ht => Atlas.tail_J B_le ht.1 ht.2
omit [Calendar] [Depth₁] [WindingPlacement.Interlude]
    [HarmonicTransfer.BufferedCylinder.Dates] [HarmonicTransfer.FarApart] [Routes] in
lemma after_season : after ⊆ season := after_J.trans J_season
omit [Calendar] [Depth₁] [WindingPlacement.Interlude]
    [HarmonicTransfer.BufferedCylinder.Dates] [HarmonicTransfer.FarApart] in
lemma high_J : high ⊆ Atlas.J := high_after.trans after_J
omit [Calendar] [Depth₁] [WindingPlacement.Interlude]
    [HarmonicTransfer.BufferedCylinder.Dates] [HarmonicTransfer.FarApart] in
lemma high_season : high ⊆ season := high_after.trans after_season

omit [Depth₁] [WindingPlacement.Interlude] [HarmonicTransfer.BufferedCylinder.Dates]
    [HarmonicTransfer.FarApart] [Routes] in
lemma onset_after : onset ∈ after :=
  ⟨(Atlas.gate_J B_le).1, subset_thicken (Real.exp_pos _) le_rfl⟩

omit [Calendar] [Depth₁] [WindingPlacement.Interlude] [HarmonicTransfer.FarApart] in
lemma finish_season : finish ∈ season := after_season finish_after

omit [HarmonicTransfer.BufferedCylinder.Dates] [HarmonicTransfer.FarApart] [Routes] [Calendar]
    [Depth₁] [WindingPlacement.Interlude] in
lemma entry_lt_onset : entry < onset :=
  Atlas.start_lt_turn Atlas.nodeV_le

abbrev full := Icc entry finish
abbrev early := Icc entry tailI
abbrev later := Icc onset finish

omit [GridOK] [Routes] [Calendar] [Depth₁] [WindingPlacement.Interlude]
    [HarmonicTransfer.BufferedCylinder.Dates] [HarmonicTransfer.FarApart] in
lemma early_full : early ⊆ full := Icc_subset_Icc_right tail_wide.2
omit [Depth₁] [WindingPlacement.Interlude] [HarmonicTransfer.FarApart] in
lemma later_after : later ⊆ after := ord_after.out onset_after finish_after
omit [Depth₁] [WindingPlacement.Interlude] [HarmonicTransfer.FarApart] in
lemma full_season : full ⊆ season := ord_season.out entry_season finish_season
omit [Calendar] [Depth₁] [WindingPlacement.Interlude] in
lemma tail_later : tailI ∈ later := ⟨(onset_lt tail_high).le, tail_wide.2⟩

/-- The pressure low loop. -/
def play : Loop where
  U := season
  a := onset
  b := tailI
  width := Stage.slow
  openU := open_season
  ord := ord_season
  left := after_season onset_after
  right := high_season tail_high
  order := (onset_lt tail_high).le
  pos := Real.exp_pos _

omit [Depth₁] [WindingPlacement.Interlude] in
lemma low_later : play.span ⊆ later := Icc_subset_Icc_right tail_wide.2
omit [Depth₁] [WindingPlacement.Interlude] in
lemma tail_low : tailI ∈ play.span := right_mem_Icc.mpr play.order

variable [Depth₂]

/- Depth bounds throughout and on the tails. -/
omit [HarmonicTransfer.BufferedCylinder.Dates] [Routes] [Calendar] [Depth₁] in
lemma depth_max (t : 𝓡) : depth t ≤ cost 811.1 :=
  (Atlas.depth_vega Atlas.nodeV_le le_rfl t).trans (Atlas.vega_hi.trans (by tfast))

omit [HarmonicTransfer.BufferedCylinder.Dates]
  [HarmonicTransfer.FarApart] [Routes] [Calendar] [Depth₁] in
lemma one_depth (t : 𝓡) : 1 ≤ depth t := Atlas.one_depth Atlas.nodeV_le t

omit [HarmonicTransfer.BufferedCylinder.Dates]
  [HarmonicTransfer.FarApart] [Routes] [Calendar] [Depth₁] in
lemma depth_d (ht : t ∈ Atlas.J) : depth t = d₁ 0 t := Atlas.depth_J Atlas.nodeV_le ht

omit [HarmonicTransfer.BufferedCylinder.Dates] [Routes] [Calendar] in
lemma depth_after (ht : t ∈ after) : depth t ≤ cost 700.1 :=
  (Atlas.tail_B Atlas.nodeV_le ht.1 ht.2).2.trans (by tfast)

omit [Calendar] [HarmonicTransfer.BufferedCylinder.Dates] in
lemma depth_high (ht : t ∈ high) : depth t ≤ cost 525.1 :=
  (depth_d (high_J ht)).trans_le
    ((Atlas.tail_depth H_le ht.2).trans (GridOK.h.hi.trans (by tfast)))

omit [HarmonicTransfer.BufferedCylinder.Dates] [Routes] [Calendar] [Depth₁] in
lemma weight_mem (t : 𝓡) : weight t ∈ Icc 1 (cost 812.4) := by
  change depth t ^ (1.3 : ℝ) ∈ _
  constructor <;> trop [one_depth t, depth_max t]

lemma depth_large (le : t ≤ hand 32) : cost 525 ≤ depth t := by
  apply le_trans _ (Depth₂.anti nodeV le)
  rw [(Depth₂.line true).nearby Atlas.nodeV_le (hand_gate (by rw [norm_ofNat_col]))]
  exact GridOK.h.lo.trans_eq (Atlas.depth_gate Atlas.nodeV_le H_le).symm

lemma hand_deep (le : t ≤ hand 32) : deep t := le_trans (by tfast) (depth_large le)

omit [HarmonicTransfer.BufferedCylinder.Day] [HarmonicTransfer.BufferedCylinder.Hall]
  [HarmonicTransfer.BufferedCylinder.Dates] [HarmonicTransfer.FarApart] [Encore]
  [Cadence.Act] [GridOK] [Routes] [Calendar] [Depth₁] [WindingPlacement.Interlude] [Depth₂] in
lemma tail_hand : tailI ≤ hand 32 := hand_mono (by norm_num)

/-! ### Stable widths -/

abbrev normal (t : 𝓡) := reach t / cost 530

open Classical in
def pulse (t : 𝓡) := if deep t then ‖margin‖ else normal t

open Classical in
/-- Temporal price, kept small for the sharp pair estimate and the low
handoff. -/
def tint (t : 𝓡) := if deep t then Real.exp (p.S 208.6) else cost 356

omit [HarmonicTransfer.BufferedCylinder.Day] [HarmonicTransfer.BufferedCylinder.Hall]
  [HarmonicTransfer.BufferedCylinder.Dates] [Encore] [Cadence.Act] [GridOK]
  [Routes] [Calendar] [Depth₁] [WindingPlacement.Interlude] [Depth₂] in
lemma normal_breadth (t : 𝓡) : normal t ≤ Atlas.breadth t := by trop [reach_pos t]

omit [HarmonicTransfer.BufferedCylinder.Dates] [GridOK] [Routes] [Calendar] [Depth₁] [Depth₂] in
lemma normal_pulse (ht : t ∈ season) : normal t ≤ pulse t := by
  unfold pulse; split
  · trop [reach_le_one ht.1]
  · exact le_rfl

section

omit [HarmonicTransfer.BufferedCylinder.Dates] [HarmonicTransfer.FarApart] [GridOK] [Routes] [Calendar] [Depth₁] [Depth₂]

lemma pulse_deep (ht : deep t) : pulse t = ‖margin‖ := by simp only [pulse, ite_eq_left ht]
lemma tint_deep (ht : deep t) : tint t = Real.exp (p.S 208.6) := by simp only [tint, ite_eq_left ht]

lemma pulse_other (ht : ¬ deep t) : pulse t = normal t := by simp only [pulse, ite_eq_right ht]
lemma tint_other (ht : ¬ deep t) : tint t = cost 356 := by simp only [tint, ite_eq_right ht]

lemma pulse_pos (t : 𝓡) : 0 < pulse t := by unfold pulse; split <;> trop [reach_pos t]

end
section

omit [HarmonicTransfer.BufferedCylinder.Dates] [GridOK] [Routes] [Calendar] [Depth₁] [Depth₂]

lemma tint_one (t : 𝓡) : 1 ≤ tint t := by unfold tint; split <;> tfast
lemma tint_le (t : 𝓡) : tint t ≤ cost 356 := by unfold tint; split <;> tfast

lemma pulse_tint (ht : t ∈ season) : pulse t * tint t < 1 := by
  unfold pulse tint; split
  · tfast
  · trop [reach_le_one ht.1]

end

omit [HarmonicTransfer.BufferedCylinder.Dates] in
lemma tick (ht : t ∈ season) (h : ‖s - t‖ ≤ pulse t) : Atlas.tick t s := by
  by_cases hd : deep t
  · apply Atlas.deep_tick Atlas.nodeV_le ht.1 hd
    exact h.trans_eq ((pulse_deep hd).trans (by rw [Atlas.small, margin, norm_cpowN, Real.exp_neg]))
  · exact Atlas.breadth_tick ht.1 ((h.trans_eq (pulse_other hd)).trans (normal_breadth _))

omit [HarmonicTransfer.BufferedCylinder.Dates]
  [HarmonicTransfer.FarApart] [Routes] [Calendar] [Depth₁] in
lemma tick_eq (h : Atlas.tick t s) : pulse s = pulse t ∧ tint s = tint t := by
  have e : deep s ↔ deep t := by unfold deep Atlas.deep; rw [h.depth_eq Atlas.nodeV_le]
  simp only [pulse, tint, normal, e, reach_eq h.2, and_self]

/-- Domains stable under the chosen pulse. -/
structure Term (T : Set 𝓡) : Prop where
  year : T ⊆ season
  stable : ∀ t ∈ T, ∀ s, ‖s - t‖ ≤ pulse t → s ∈ T

section

omit [HarmonicTransfer.BufferedCylinder.Dates]

lemma season_term : Term season :=
  ⟨Subset.rfl, fun _ ht _ h => (tick ht h).screen Atlas.nodeV_le ht⟩

lemma common_term (hi : i ≤ t1.m) : Term (ReferenceMotion.common i) :=
  have sub : ReferenceMotion.common i ⊆ season := fun _ ht => J_season (Atlas.tail_J hi ht.1 ht.2)
  ⟨sub, fun _ ht _ h =>
    ⟨(season_term.stable _ (sub ht) _ h).1, mem_thicken_of_close ht.2 (tick (sub ht) h).1⟩⟩

lemma high_term : Term high := common_term H_le
lemma after_term : Term after := common_term B_le

end

lemma pace_fits (ht : t ∈ season) (h : x ∈ geometryPace t) : ‖x‖ ≤ pulse t := by
  have estimate {q : ℚ} (le : t ≤ finish - PressureLaw.gap q) : ‖PressureLaw.gap q‖ ≤ reach t :=
    norm_le_reach (cpowN_pos _).le (le_sub_comm.mp le)
  rcases h with h | h | h
  · exact h.2.trans_eq (pulse_deep (hand_deep h.1)).symm
  · exact h.2.trans ((normal_pulse ht).trans' (by trop [estimate h.1]))
  · exact h.2.trans ((normal_pulse ht).trans' (by trop [estimate h.1]))

lemma low_deep (ht : t ∈ play.span) : deep t := hand_deep (ht.2.trans tail_hand)

lemma low_fits (ht : t ∈ play.span) (h : x ∈ play.step) : ‖x‖ ≤ pulse t := by
  rw [pulse_deep (low_deep ht)]
  exact h.trans (by change Stage.slow ≤ _; tfast)

end

/-!
## Designation of the pressure office

Motion in hats is `PressureFeedback.VorticityClearance.Rough.y`; the pressure uses **late labels**,
via the relabeling `PressureFeedback.Atlas.anchor`. This will give a close
comparison (on `wide`, in the `high` collar) between

* the smooth pressure geometry (`sun`) from the EP path and
* the cleared one (`shade`) from the rough path.
-/

section

variable [Scale]
variable [HarmonicTransfer.Material.Farm]

structure Between (r : ℝ) (K : Set AsymptoticVector3) (s : ℝ) : Prop where
  belt : KSet K
  inside : yard r ⊆ K
  covers : K ⊆ yard s

/-- Fix supports and a parcel for the smooth trajectory. -/
class Plots where
  inner : Set AsymptoticVector3
  block : Set AsymptoticVector3
  border : Set AsymptoticVector3
  point : AsymptoticVector3
  inner_range : Between 6.45 inner 6.50
  block_range : Between 6.95 block 7
  border_range : Between 7.50 border 7.59
  point_mem : point ∈ yard 1

variable [Plots]
open Plots

abbrev ward := yard 7.6

variable [Params] [HarmonicTransfer.BufferedCylinder.Day] [HarmonicTransfer.BufferedCylinder.Hall]
  [Cadence.Act] [Encore] [WindingPlacement.Interlude] [LaunchLabels.Address]

/- A and B lanes (`WindingPlacement.active` is their union). Only A lanes are used
for pressure stations; cleared vorticity can live only on B lanes. -/
abbrev activeA := WindingPlacement.lanes false
abbrev activeB := WindingPlacement.lanes true

def site : Venue :=
  ⟨⟨high, ward⟩, inner, block, border, activeA⟩

variable [Playbill.FinalID]

abbrev sun := Atlas.old

abbrev clock : Clock := ⟨fun t => sun (t, point), onset, weight⟩

variable [Atlas.Charts] [VorticityClearance.Rough]

/-- From hats to late labels. -/
abbrev push := Atlas.anchor
abbrev pull := Atlas.undo push
abbrev shade := Atlas.roughLate

/-- Steering vector in late labels, matched to the station axis in motion labels. -/
def steer (i : Station) (x : AsymptoticVector3) : AsymptoticVector3 :=
  Atlas.jac push (pull x) *ᵥ PressureLaw.fixed i

variable [FinalInsertion.Collars] [VorticityClearance.Motif]

def mask (i : Station) (x : AsymptoticVector3) : 𝓡 :=
  (FinalInsertion.Station.port i).chirp (WindingPlacement.phase (x 2)) ^ 2

def smooth := (scan sun).build tailI
def shadow := (scan shade).build tailI
def clear : Cut := ⟨⟨shadow, steer⟩, VorticityClearance.rhythm, mask⟩

abbrev office : Office := ⟨site, smooth, clear⟩

variable [HarmonicTransfer.FarApart] [GridOK] [Calendar] [Routes]
    [HarmonicTransfer.BufferedCylinder.Dates]

abbrev floor : Floor := ⟨play, pull⟩

/-- Designate these choices to the pressure construction, which can
then refer to them with minimal dependencies. -/
class Designation [c : Clock] [f : Floor] [o : Office] : Prop where
  clock : c = clock
  floor : f = floor
  office : o = office

end

theorem designate :
    WStep (HarmonicTransfer.FarApart GridOK Calendar Routes
      HarmonicTransfer.BufferedCylinder.Dates Depth₁ Depth₂
      YardLaws ReferenceMotion.Plate.Static Playbill.FinalID
        CoupledStages.StageGeometry VorticityClearance.Motif Atlas.Charts
      VorticityClearance.Rough FinalInsertion.Collars LaunchLabels.Address)
      (Plots Clock Floor Office Designation : Synced) := by
  filter_upwards
  intros
  obtain ⟨i, hi⟩ := YardLaws.margin (r := 6.45) (s := 6.50) (by norm_num) (by norm_num)
  obtain ⟨q, hq⟩ := YardLaws.margin (r := 6.95) (s := 7) (by norm_num) (by norm_num)
  obtain ⟨w, hw⟩ := YardLaws.margin (r := 7.50) (s := 7.59) (by norm_num) (by norm_num)
  obtain ⟨x, hx⟩ := ReferenceMotion.Plate.Static.puncture
  let : Plots := ⟨i, q, w, x,
    ⟨hi.1, hi.2.1, hi.2.2⟩, ⟨hq.1, hq.2.1, hq.2.2⟩, ⟨hw.1, hw.2.1, hw.2.2⟩, hx⟩
  let := clock
  let := floor
  let := office
  exact ⟨_, _, _, _, Designation.mk rfl rfl rfl, ⟨rfl, fun _ => rfl⟩⟩

/-!
## Smooth pressure geometry and early office promises

Use EP itinerary zero for the sun (zero P angle offset).
Hence the Euler velocity decomposition including smooth incident,
and exact workspace retention from the EP prices. The fixed parcel
is already available, with temporal regularity from the same prices,
before making any comparison with cleared trajectories.
-/

open ReferenceMotion Plots

section
variable [Scale] [p : Params]
variable {x : AsymptoticVector3} {t : 𝓡} {q : Event}

wvariable YardLaws

abbrev field := yard 8
abbrev board (T : Set 𝓡) : Board := ⟨T, ward⟩

lemma region : OpenRep ward := YardLaws.region _
lemma region8 : OpenRep field := YardLaws.region _
omit p [YardLaws] in
lemma ward_field : ward ⊆ field := yard_mono (by norm_num)

section
wvariable Plots

section

omit p [YardLaws]

lemma point_ward : point ∈ ward := yard_mono (by norm_num) point_mem

lemma inner_block : Plots.inner ⊆ block :=
  inner_range.covers.trans ((yard_mono (by norm_num)).trans block_range.inside)

lemma block_border : block ⊆ border :=
  block_range.covers.trans ((yard_mono (by norm_num)).trans border_range.inside)

lemma border_ward : border ⊆ ward := border_range.covers.trans (yard_mono (by norm_num))
lemma inner_ward : Plots.inner ⊆ ward := inner_block.trans (block_border.trans border_ward)

end

end

variable [HarmonicTransfer.FarApart] [HarmonicTransfer.BufferedCylinder.Day]
    [HarmonicTransfer.BufferedCylinder.Hall]

omit [HarmonicTransfer.FarApart] in
lemma high_board : (board high).OK := ⟨high_rep, region, ord_high⟩

section
wvariable HarmonicTransfer.BufferedCylinder.Dates Plots Cadence.Act LaunchLabels.Address

lemma site_ok : site.OK where
  board := high_board
  wide := wide_high
  inner := inner_range.belt
  law := block_range.belt
  outer := border_range.belt
  core := inner_block
  cover := block_border
  workspace := border_ward
  bound _ hx := (YardLaws.size8 (ward_field hx)).trans (by tfast)
  thick _ hx _ hd := YardLaws.add hx (hd.2.trans (by tfast))

end

section
wvariable Plate.Static

omit [YardLaws] [HarmonicTransfer.FarApart] in
lemma room_of_seen {y : AsymptoticVector3} (h : y ∈ Plate.seen 0 t 8) (ht : t ∈ Ports.exposure) :
    ‖HarmonicTransfer.Slot.rStar‖ ≤ ‖y - HarmonicTransfer.Slot.center t‖ := by
  obtain ⟨x, hx, rfl⟩ := h
  have e := Plate.Static.clear _ ht _ (yard8_band hx)
  rw [Moments.position, norm_smul, norm_inv] at e
  change ‖HarmonicTransfer.Slot.rStar‖ ≤ ‖Plate.parcel x t - HarmonicTransfer.Slot.center t‖
  trop [e]

end

section
variable [Encore] [Cadence.Act]

omit [HarmonicTransfer.FarApart] in
lemma season_board : (board season).OK := ⟨LaunchDepth.Track.open_screen t2 _, region, ord_season⟩

end

wvariable Playbill.Premiered Geo.Final.Premium

namespace Sun
open Playbill.FinalID

abbrev a := PolarPhase.pAngles 0
abbrev edge := yard Playbill.duo.edge

omit [YardLaws] [HarmonicTransfer.FarApart] [LaunchLabels.Address]
  [HarmonicTransfer.BufferedCylinder.Signal] [Repinning.Base] [HarmonicTransfer.Return.Baseline]
  [CoupledStages.StageGeometry] [Playbill.GhostID] [Playbill.Premiered] in
lemma passage : ∃ h, Geo.Final.Passage sun 0 h := by
  obtain ⟨h, _, pay⟩ := (Geo.Final.Premium.price (Nat.zero_le _)).passage
  have g := pay 0
  rw [f.sample_YP] at g
  exact ⟨_, g⟩

omit [YardLaws] [HarmonicTransfer.FarApart] [Geo.Final.Premium] in
lemma run : SupplementaryPaths.Tour t1 0 field edge WindingPlacement.gate₁ (f.mint 0) sun f.x 0 :=
  (Playbill.Premiered.finale.journey a).tour (Nat.zero_le _)

/-- Ambient domain for the sun geometry; pressure uses it on the ward
(within the field) and on the high collar in time. -/
abbrev pad := Atlas.J ×ˢ field

omit [YardLaws] [HarmonicTransfer.FarApart] [LaunchLabels.Address]
  [HarmonicTransfer.BufferedCylinder.Signal] [Repinning.Base] [HarmonicTransfer.Return.Baseline]
  [CoupledStages.StageGeometry] [Playbill.GhostID] [Playbill.Premiered] in
lemma level (hq : q ∈ pad) : Level sun q :=
  have h := passage.choose_spec.level _ hq.1 _ hq.2
  ⟨_, h.1, h.2.1⟩

omit [YardLaws] [HarmonicTransfer.FarApart] in
lemma regular : Regular sun pad :=
  Regular.of_euler run.euler run.euler.move.op Subset.rfl (fun _ => level)

omit p [YardLaws] [HarmonicTransfer.FarApart] [HarmonicTransfer.BufferedCylinder.Day]
  [HarmonicTransfer.BufferedCylinder.Hall] [Plate] [LaunchLabels.Address]
  [HarmonicTransfer.BufferedCylinder.Signal] [Repinning.Base]
  [HarmonicTransfer.Return.Baseline] [CoupledStages.StageGeometry]
  [Playbill.GhostID] [Playbill.FinalID] [Playbill.Premiered] [Geo.Final.Premium] in
lemma edge_belt : edge ⊆ yard 6.4 :=
  yard_mono (by change (6.28 : ℝ) ≤ _; norm_num)

omit [YardLaws] [HarmonicTransfer.FarApart] [Geo.Final.Premium] in
lemma support (hq : q ∈ pad) (hne : skew sun q ≠ 0) : q.2 ∈ yard 6.4 :=
  edge_belt (run.euler.inside hq (mt skew_eq_zero.mpr hne)).2

section
wvariable Plate.Static

omit [YardLaws] [HarmonicTransfer.FarApart] in
lemma space (hq : q ∈ pad) : Space q.1 (sun q) := by
  refine ⟨run.size _ hq, room_of_seen ?_⟩
  exact ((passage.choose_spec.slice _ hq.1).yard_images _ le_rfl).subset ⟨q.2, hq.2, rfl⟩

end

wvariable Plots

omit p [YardLaws] [HarmonicTransfer.FarApart] [HarmonicTransfer.BufferedCylinder.Day]
  [HarmonicTransfer.BufferedCylinder.Hall] [Plate] [LaunchLabels.Address]
  [HarmonicTransfer.BufferedCylinder.Signal] [Repinning.Base]
  [HarmonicTransfer.Return.Baseline] [CoupledStages.StageGeometry]
  [Playbill.GhostID] [Playbill.FinalID] [Playbill.Premiered] [Geo.Final.Premium] in
lemma belt_inner : yard 6.4 ⊆ Plots.inner :=
  (yard_mono (by norm_num)).trans inner_range.inside

variable [Encore] [Cadence.Act] [GridOK] [Routes]

omit [Plate] [LaunchLabels.Address] [HarmonicTransfer.BufferedCylinder.Signal]
    [Repinning.Base] [HarmonicTransfer.Return.Baseline] [CoupledStages.StageGeometry]
    [Playbill.GhostID] [Playbill.FinalID] [Playbill.Premiered] [Geo.Final.Premium] [Plots]
    [YardLaws] [HarmonicTransfer.FarApart] in
lemma high_pad : high ×ˢ ward ⊆ pad := prod_mono high_J ward_field

omit [Plots] [YardLaws] [LaunchLabels.Address] [HarmonicTransfer.BufferedCylinder.Signal]
    [Repinning.Base] [HarmonicTransfer.Return.Baseline] [CoupledStages.StageGeometry]
    [Playbill.GhostID] [Playbill.Premiered] [HarmonicTransfer.FarApart] in
lemma rate (ht : t ∈ high) : Geo.Final.Slice sun 0 t :=
  passage.choose_spec.slice _ (high_J ht)

omit [YardLaws] [Geo.Final.Premium] [HarmonicTransfer.FarApart] in
lemma holds : site.b.Holds site.R smooth.B :=
  fun t ht x hx hne => belt_inner (support (q := (t, x)) (high_pad ⟨ht, hx⟩) hne)

omit [Geo.Final.Premium] [HarmonicTransfer.FarApart] in
/-- Euler velocity, vorticity support inside the inner belt; wake zero. -/
lemma velocity (ht : t ∈ high) :
    MovingDomain.Velocity ward Plots.inner (slice sun t) (slice (PressureLaw.dot sun) t)
      (f.x.ambient t ∘ slice sun t) := by
  have ht' := high_J ht
  have vel := run.euler.toCurrent.velocity_prod ht'
  have sub := edge_belt.trans belt_inner
  have inset : MovingDomain.Inset ward Plots.inner := ⟨_, inner_range.belt, Subset.rfl, inner_ward⟩
  rw [← (Playbill.Premiered.finale.journey a).wake.zero ht']
  exact (vel.restrict region ward_field ⟨_, inner_range.belt, sub, inner_ward⟩).widen inset sub

variable [WindingPlacement.Interlude] [Depth₂]

omit [Plots] [YardLaws] in
lemma chrono (ht : t ∈ high) : Chrono sun field t (pulse t) (tint t) := by
  have fee := (pulse_tint (high_season ht)).le
  have unit : ∀ x ∈ field, ‖sun (t, x)‖ ≤ 1 :=
    fun _ hx => run.size _ ⟨high_J ht, hx⟩
  have reg : ∀ x ∈ field, RegularAt sun (t, x) := fun _ hx => regular.regAt ⟨high_J ht, hx⟩
  by_cases h : deep t
  · have low := (rate ht).low (le_trans (by tfast) (h.trans_eq (depth_d (high_J ht))))
    refine Chrono.caught low.1 ?_ ?_ Subset.rfl fee unit reg
    · rw [pulse_deep h]; tfast
    · rw [tint_deep h]; tfast
  refine Chrono.caught (rate ht).caught ?_ ?_ Subset.rfl fee unit reg
  · rw [pulse_other h]; trop [Ports.reach_pos t]
  · rw [tint_other h]; tfast

omit [Plots] [YardLaws] [LaunchLabels.Address] [HarmonicTransfer.BufferedCylinder.Signal]
    [Repinning.Base] [HarmonicTransfer.Return.Baseline] [CoupledStages.StageGeometry]
    [Playbill.GhostID] [Playbill.Premiered] [WindingPlacement.Interlude] [Depth₂]
    [HarmonicTransfer.FarApart] in
lemma retains (ht : t ∈ high) {r : ℝ} (hr : r ≤ 8) :
    slice sun t '' yard r = Plate.seen 0 t r :=
  (rate ht).yard_images r hr

omit [YardLaws] [LaunchLabels.Address] [HarmonicTransfer.BufferedCylinder.Signal]
    [Repinning.Base] [HarmonicTransfer.Return.Baseline] [CoupledStages.StageGeometry]
    [Playbill.GhostID] [Playbill.Premiered] in
lemma trail (ht : t ∈ high) :
    ‖sun (t, point) - Plate.y 0 (t, point)‖ ≤ (cost 305)⁻¹ ∧ sun (t, point) ∈ Plate.seen 0 t 1 :=
  ⟨((rate ht).shadow _ (ward_field point_ward)).1.trans
    (by trop [(one_depth t).trans_eq (depth_d (high_J ht))]),
    (retains ht (by norm_num)).subset ⟨_, point_mem, rfl⟩⟩

omit [YardLaws] [WindingPlacement.Interlude] [Depth₂] [HarmonicTransfer.FarApart] in
lemma arc_reg : RegularOn (arc sun point) high :=
  regular.reg.comp (f := fun t => (t, point)) (by fun_prop)
    (fun _ ht => high_pad ⟨ht, point_ward⟩)

section

omit [YardLaws]

lemma point_rate (ht : t ∈ high) : JetBound (taps (pulse t)) (arc sun point) t 1 :=
  (chrono ht).position _ (ward_field point_ward)

lemma point_speed (ht : t ∈ high) :
    JetBound (taps (pulse t)) (dirDerivWithin univ 1 (arc sun point)) t (cost 540) :=
  ((chrono ht).velocity _ (ward_field point_ward)).mono ((tint_le t).trans (by tfast))

lemma paid (ht : t ∈ high) :
    Moments.Paid False (Moments.steps (beat t)) 1 (arc sun point) t (cost 540) :=
  have sub : Moments.steps (beat t) ⊆ taps (pulse t) :=
    fun _ hx => le_trans hx ((normal_pulse (high_season ht)).trans' (by
      unfold beat; trop [Ports.reach_pos t]))
  ⟨((point_rate ht).mono_set sub).mono (by tfast), (point_speed ht).mono_set sub,
   fun h => h.elim⟩

end

omit [HarmonicTransfer.Material.Farm] [YardLaws] [Plate] [LaunchLabels.Address]
    [HarmonicTransfer.BufferedCylinder.Signal] [Repinning.Base]
    [HarmonicTransfer.Return.Baseline] [CoupledStages.StageGeometry] [Playbill.GhostID]
    [Playbill.FinalID] [Playbill.Premiered] [Geo.Final.Premium] [Plots] [Routes]
    [WindingPlacement.Interlude] [Depth₂] in
lemma gate : ReferenceMotion.toll nodeH ≤ cost 539 := by
  unfold toll; trop [GridOK.h.hi, GridOK.h.lo]

end Sun
end

end PressureFeedback.PressureColumns

end

end OAI.MathematicalPhysics.NavierStokes
