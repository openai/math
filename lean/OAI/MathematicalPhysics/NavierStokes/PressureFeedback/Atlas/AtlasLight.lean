module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Premium
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Sharp.TraceThroughApertureSlots
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ClockAgreement.Comparisons
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Hours
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Layout
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.DepthNormalization
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ProofsFilm


open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.Atlas

open Cadence Analysis.AsymptoticField Set PressureFeedback PortEnvironment MovingDomain
open Ports ShearAmplifier ShearAmplifier.Sharp VorticityClearance FinalInsertion
open scoped FastCol Matrix Matrix.Norms.Elementwise

set_option autoImplicit false

section
variable [Scale] [p : Params]

section
wvariable HarmonicTransfer.BufferedCylinder.Day HarmonicTransfer.BufferedCylinder.Hall Act Encore

/-- The short pose for all the KH theaters. -/
public class ScreenOK [Screen] [Cleared] : Prop where
  short : Screen.short = shortPose

end

namespace Theater

-- Group by stage within this proof; don't trim every private lemma.

/-! ## Calendar and depths -/

wvariable HarmonicTransfer.FarApart GridOK Calendar Routes
  HarmonicTransfer.BufferedCylinder.Dates Depth₁ Depth₂
  HarmonicTransfer.Material.Farm LaunchLabels.Address
variable {t s : 𝓡}

omit [Depth₁] [WindingPlacement.Interlude] [Depth₂] in
lemma gate_dusk : dusk ⊆ stage :=
  fun _ h => (Launch.era_lot h.1 h.2).1

omit [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates]
  [Depth₁] [HarmonicTransfer.Material.Farm] [LaunchLabels.Address] in
lemma early_deep (ht : t ∈ stage) (he : t ∈ (LaunchDepth.Track.early t2)) : t ∈ Sharp.deep :=
  ⟨ht, le_trans (by tfast) (through_t2 nodeV_le he)⟩

omit [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁]
  [HarmonicTransfer.Material.Farm] [LaunchLabels.Address] in
lemma pair_deep (p : t ∈ (LaunchDepth.Track.pairBand t2) nodeV) :
    t ∈ Sharp.deep ∧ big 810 ≤ dipped nodeV t := by
  have b := (Routes.routes₂.pair nodeV_lt).subset p
  exact ⟨early_deep ⟨Calendar.two.pair nodeV_lt p, b.1⟩
    (Routes.routes₂.to_mono nodeV_lt le_rfl b.2),
    le_trans (by tfast) (at_V b.2)⟩

omit [Routes] [Depth₁] [WindingPlacement.Interlude] [Depth₂]
  [HarmonicTransfer.Material.Farm] [LaunchLabels.Address] in
lemma ray_screen (ht : t ∈ stage) {w} (hw : w ∈ Launch.K.dial.width t) :
    ∀ z ∈ MovingDomain.slit, t + z * w ∈ stage := by
  intro z hz
  apply tick.screen _ nodeV_le ht
  apply strip_tick ht.1 (k_strip t hw)
  rw [add_sub_cancel_left, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (MovingDomain.norm_le_of_slit hz)

omit [Calendar] [Routes] [HarmonicTransfer.BufferedCylinder.Dates]
  [HarmonicTransfer.Material.Farm] [LaunchLabels.Address] in
lemma late_B (ht : t ∈ Sharp.late) :
    t ∈ J ∧ dipped t2.m t ≤ big 701 := by
  exact dipped_late le_rfl ht.1.1 ht.2

omit [Depth₁] in
lemma moon_times (ht : t ∈ dusk) (hs : s ∈ dusk) (h : ‖s - t‖ ≤ Era.low) :
    t ∈ Sharp.deep ∧ s ∈ Sharp.deep ∨
      t ∈ ClockAgreement.pairK.comparison.S ∧ s ∈ ClockAgreement.pairK.comparison.S := by
  have c := h.trans_lt (by tfast : Era.low < collar)
  rcases Routes.routes₂.split t2.m t with e | e
  · left
    exact ⟨early_deep (gate_dusk ht) e,
      early_deep (gate_dusk hs) (mem_thicken_of_close e c)⟩
  · exact .inr ⟨⟨(gate_dusk ht).1, e⟩, ⟨(gate_dusk hs).1, mem_thicken_of_close e c⟩⟩

/-! ## Pricing in red -/

wvariable Premium

variable {x : AsymptoticVector3}

abbrev Y := rawPose 0

omit [HarmonicTransfer.FarApart] [GridOK] [Calendar] [Routes]
  [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Depth₂] in
lemma midday (hx : x ∈ red) (ht : t ∈ stage) :
    LeadingFrame.Bill (dipped nodeV t) (tall (dipped nodeV t))
      (big 351) (big 351) (MovingDomain.frame Y (t, x)) :=
  (((Premium.raw 0).flag.lane _ hx).receipt.shape _ ht).toBill

omit [HarmonicTransfer.FarApart] [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Depth₂] in
lemma lane_brand (hx : x ∈ red) : brand 0 x = 0 :=
  have h := start_screen (show t2.m ≤ t2.m from le_rfl)
  (Premium.short.spin (_, x) ⟨h, hx.1⟩).symm.trans
    ((Premium.short.flag.lane _ hx).quiet _ h)

omit [Routes] [Depth₁] [Depth₂] in
/-- Arc control for relative propagation on a K width. -/
lemma small_arc (hx : x ∈ red) (ht : t ∈ stage)
    {w} (hw : w ∈ Launch.K.dial.width t) :
    Fare (fun z => LeadingFrame.rel (path Y x) t (t + z * w) - 1) (spn (-0.02)) := by
  have q := ((Premium.raw 0).flag.lane _ hx).receipt
  have price : ‖w‖ * LeadingFrame.Source.clear.fee ≤ spn (-0.02) := by
    rw [LeadingFrame.Source.fee]
    trop [k_rate ht.1 hw]
  exact (LeadingFrame.rel_fare q.toRuns (ray_screen ht hw) (q.day _ ht _ (k_strip _ hw))
    (price.trans_lt (by tfast))).mono price

/-- On the moon test, use the better strain bound. -/
lemma low (hx : x ∈ red) (ht : t ∈ dusk) (hs : s ∈ dusk) (h : ‖s - t‖ ≤ Era.low) :
    ‖LeadingFrame.rel (path Y x) t s‖ ≤ 1 := by
  have q := (Premium.raw 0).flag.lane _ hx
  refine LeadingFrame.rel_short (c := chill) q.receipt.toRuns ?_ ?_ ?_
  · exact (LaunchDepth.Track.ord_screen t2 _).uIcc_subset (gate_dusk ht) (gate_dusk hs)
  · intro u hu
    have d : u ∈ dusk := uIcc_subset_Icc ht hs hu
    exact (q.faster u (gate_dusk d)
      (le_trans (by tfast) (rise_depth nodeV_le d.2))).strain
  · unfold Era.low at h
    trop [h]

/-! ## Synchronization and readiness -/

wvariable ScreenOK Publish StationLaw DipOrder ClockAgreement.ClearAgreement

variable {r : Station}

omit [HarmonicTransfer.FarApart] [GridOK] [Calendar] [Routes]
  [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Depth₂] [Rough] [Premium]
  [ScreenOK] [StationLaw] [DipOrder] [ClockAgreement.ClearAgreement] in
lemma V_eq (r : Station) (x) : (arena r).V x = roll Y x := by
  change roll InsertionBounds.base.Y x = _
  rw [Publish.y]

omit [StationLaw] [DipOrder] [HarmonicTransfer.FarApart]
  [HarmonicTransfer.BufferedCylinder.Dates] [Depth₁] [Depth₂] in
/-- Synchronization at 128-stroke budget with zero initial spin. -/
lemma sync (hx : x ∈ red) :
    ClockAgreement.Agreement (arena r).c 128 0 ((arena r).V x) ((arena r).N x) := by
  change ClockAgreement.Agreement _ 128 0
    (fun t => MovingDomain.frame InsertionBounds.base.Y (t, x)) (fun t => MovingDomain.frame Screen.short (t, x))
  rw [Publish.y, ScreenOK.short, ← lane_brand hx]
  exact ClockAgreement.ClearAgreement.law 0 ⟨hx.1, .inl hx.2⟩

lemma times (r : Station) : (arena r).Times where
  ok := by
    obtain ⟨x, hx⟩ := StationLaw.nonemptyU r
    exact (sync (r := r) (r.red hx)).valid.ok
  tilt := by tfast
  fee := by tfast
  long _ ht := dist_hours ht.1 (start_screen nodeV_le).1
  short _ ht := dist_hours ht.1 (start_screen le_rfl).1
  r t _ := ⟨one_dipped le_rfl _,
    (((dipped_le _ _).trans (depth_max le_rfl t)).trans_eq Depth₂.endR).trans (by tfast)⟩
  rV t _ := one_dipped nodeV_le t
  turn _ _ h _ hs :=
    le_trans (by tfast)
      (h.trans (dipped_before le_rfl (lt_of_lt_of_le (by tfast) h) hs))
  late _ ht := ⟨ht.1.1, neck_J (late_B ht).1⟩
  endDepth _ ht := (late_B ht).2
  cover t ht := (Routes.routes₂.split t2.m t).elim
    (fun h => .inr (early_deep ht h)) (fun h => .inl ⟨ht.1, h⟩)
  deep _ ht := ht.1
  earlier t ht := by
    refine ⟨ht.2, fun s hs => ?_⟩
    have b := dipped_before nodeV_le (lt_of_lt_of_le (by tfast) ht.2) hs
    exact ⟨⟨(LaunchDepth.Track.ord_screen t2 nodeV).uIcc_subset
      (start_screen nodeV_le) ht.1 hs, ht.2.trans b⟩,
      b.trans (le_mul_of_one_le_left (zero_le_one.trans (one_dipped nodeV_le s)) (by tfast))⟩
  sun _ ht := pair_deep (subset_thicken (Real.exp_pos _) ht)
  moon _ _ h := moon_times h.1 h.2.1 h.2.2
  suffix := hours_ord.inter (LaunchDepth.Track.ord_suffixBand t2 _)
  through _ _ h := ⟨h.2.2, fun u hu => ⟨h.1, uIcc_subset_Icc h.1 h.2.1 hu,
    (col_step hu).trans h.2.2⟩⟩
  ray _ ht _ hw := ⟨(k_rate ht.1 hw).trans (by tfast), ray_screen ht hw⟩

lemma ready (r : Station) : (arena r).Ready where
  toTimes := times r
  unit := StationLaw.unit _
  edge _ hx _ hv := by
    apply Station.step (s := r) hx
    · rw [norm_asymptoticVector3]
      exact max_le (hv.1.trans (by tfast)) (hv.2.trans (by tfast))
    · exact hv.2.trans_lt (by tfast)
  sync _ hx := sync (r.red hx)
  span _ hx t ht := by
    rw [V_eq]
    have n : ‖(arena r).d‖ = 1 := norm_axis (StationLaw.unit _)
    apply (Geo.Tang.upper' (midday (r.red hx) ht).hor (u := (arena r).d) rfl).trans
    change _ ≤ big 699.99 / dipped nodeV t
    trop [n, one_dipped nodeV_le t]
  cost x hx t ht := by
    change ‖MovingDomain.frame Screen.short (t, x)‖ ≤ kp 8
    rw [ScreenOK.short]
    apply (Premium.short.glass.size (t, x) ⟨ht, (r.red hx).1⟩).strain_width.trans
    trop [one_depth le_rfl t, (depth_max le_rfl t).trans_eq Depth₂.endR]
  deepBounds _ hx := by
    rw [V_eq]
    intro t ht
    have m := midday (r.red hx) ht.1
    have g : kp 0.548 ≤ dipped nodeV t := ht.2
    refine ⟨fun i hi => (m.hor i hi).trans ?_, m.ver.trans ?_⟩
    · change _ ≤ big 799 / dipped nodeV t
      trop [g]
    · change _ ≤ big 799 * dipped nodeV t ^ 2
      trop [g]
  smallArc x hx := by
    rw [V_eq]
    exact fun _ ht _ hw => small_arc (r.red hx) ht hw
  relative x hx t ht v hv := by
    rw [V_eq, V_eq]
    have a := (Premium.wide 0 t ht _ (r.red hx) (x + v)
      (by rw [add_sub_cancel_left]; exact hv.1.trans (by tfast))
      (by rw [Pi.add_apply, add_sub_cancel_left]; exact hv.2)).1
    change ‖roll Y (x + v) t * (roll Y x t)⁻¹ - 1‖ < 1 at a
    trop [a]
  low _ hx _ _ h := by
    rw [V_eq]
    exact low (r.red hx) h.1 h.2.1 h.2.2

end Theater
end

public theorem screen : WStep (HarmonicTransfer.BufferedCylinder.Day
    HarmonicTransfer.BufferedCylinder.Hall Encore Act Cleared)
    (Screen : ScreenOK) := by
  filter_upwards
  intros
  let _ : Screen := ⟨shortPose⟩
  exact ⟨inferInstance, ⟨rfl⟩⟩

public theorem lights :
    WStep (HarmonicTransfer.FarApart GridOK Calendar Routes
      HarmonicTransfer.BufferedCylinder.Dates Depth₁ Depth₂ DipOrder
      ScreenOK Premium Publish ClockAgreement.ClearAgreement FinalInsertion.StationLaw)
        (: Lights) := by
  filter_upwards
  intros
  exact ⟨Theater.ready, watch_screen, start_turn, fun _ h => (Theater.pair_deep h.2).1⟩

end PressureFeedback.Atlas

end

end OAI.MathematicalPhysics.NavierStokes
