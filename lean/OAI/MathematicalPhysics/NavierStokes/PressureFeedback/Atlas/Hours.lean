module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Canvas
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Year
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Sloop.Piece

/-!
# Hours on Atlas screens

Schedule toolkit for complete launches from the second regular winding
(`t2`). The time set `t2.screen i` persists under small changes and
includes the final phase (`J`, launch 0 on `t1`). Motion prices use two
depth functions on each such screen:

* `depth`, monotone (nonincreasing)
* `dipped`, agrees except that it dips inside a neck subinterval
  [dipStart, dipEnd], during which `depth` is parked at the split scale.

Both are stable under small moves. See `PressureFeedback.Cadence.Depth₂`.

This file supplies persistence at several widths, together with
price comparisons across schedules, including gates, cutoffs,
and dipped versus base depth.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.Atlas

open Cadence PortEnvironment Analysis.AsymptoticField WindingPlacement Ports Set
open BufferedCylinder (Dates Day Hall)
open scoped FastCol

variable [Scale] [p : Params]
variable {i j : ℕ} {s t : 𝓡}

lemma dist_hours [HarmonicTransfer.FarApart] (ht : t ∈ hours) (hs : s ∈ hours) : ‖t - s‖ ≤ 1 := by
  trop [norm_hours ht, norm_hours hs]

/-! ### Local constancy -/

/-- Local neighborhood for times. The reach clause keeps us within
`hours`, including near its right end; the collar clause pins depth. -/
def tick (t s : 𝓡) := ‖s - t‖ < collar ∧ ‖s - t‖ < reach t

lemma tick.breadth_eq (h : tick t s) : breadth s = breadth t := by
  rw [breadth, breadth, reach_eq h.2]

lemma breadth_pos (t : 𝓡) : 0 < breadth t :=
  div_pos (reach_pos _) (Real.exp_pos _)

section
variable [HarmonicTransfer.FarApart]

lemma breadth_bound (ht : t ∈ hours) : breadth t ≤ (big 356)⁻¹ := by
  trop [reach_pos t, reach_le_one ht]

lemma tick.track {c : VorticityPreparation.LaunchDepth.Track} (h : tick t s) (ok : Seasons c)
    (hi : i ≤ c.m) (ht : t ∈ (LaunchDepth.Track.screen c) i) : s ∈ (LaunchDepth.Track.screen c) i :=
  ⟨of_near_mem_hours ht.1 (le_trans (by norm_num) (ok.margin hi ht.2).le) h.2,
    mem_thicken_of_close ht.2 h.1⟩

lemma breadth_tick (ht : t ∈ hours) (h : ‖s - t‖ ≤ breadth t) : tick t s :=
  ⟨(h.trans (breadth_bound ht)).trans_lt (by tfast), by trop [h, reach_pos t]⟩

end

/-! ### Tracks -/

variable [BufferedCylinder.Day] [BufferedCylinder.Hall]

lemma ord_J : J.OrdConnected := LaunchDepth.Track.ord_screen t1 0

lemma open_J : OpenRep J := LaunchDepth.Track.open_screen t1 0

abbrev strip_width := Launch.Strip.dial.width

/-- Through a marker before strip pin ends (collar included). Covers
all moments with depth at least [490]; see `to_prefix`. -/
abbrev prefixDays := LaunchDepth.Track.toGate t1 nodeStar

variable [Act] [Encore]

section
variable [Calendar] [HarmonicTransfer.FarApart]

lemma tick.screen (h : tick t s) (hi : i ≤ t2.m) (ht : t ∈ (LaunchDepth.Track.screen t2) i) :
    s ∈ (LaunchDepth.Track.screen t2) i := h.track Calendar.two hi ht

lemma tick.J_screen (h : tick t s) (ht : t ∈ J) : s ∈ J := h.track Calendar.one (Nat.zero_le _) ht

end

section
variable [GridOK]

lemma nodeV_lt : nodeV < t2.m := GridOK.v.lt

lemma nodeV_le : nodeV ≤ t2.m := nodeV_lt.le

lemma vega_lo : big 811 ≤ vega := GridOK.v.lo

lemma vega_hi : vega ≤ Real.exp (p.B 811 + p.S 270) := GridOK.v.hi

lemma J_iff : t ∈ J ↔ t ∈ hours ∧ Fringe collar t1.launch t :=
  and_congr_right fun _ => PortEnvironment.path.trans (by rw [GridOK.timed₁.laws.start_zero])

lemma tail_J (hj : j ≤ t1.m) (ht : t ∈ hours)
    (sj : t ∈ (LaunchDepth.Track.suffixBand t1) j) : t ∈ J :=
  J_iff.mpr ⟨ht, (Fringe.le (GridOK.timed₁.laws.launch_lt hj).le).trans (suffixBand.mp sj)⟩

lemma neck_J (ht : t ∈ J) : t ∈ (LaunchDepth.Track.suffixBand t2) t2.m := by
  rw [suffixBand, GridOK.finish₂]
  exact (Fringe.le Sloop.neck_lt_launch.le).trans (J_iff.mp ht).2

lemma start_neck (hi : i ≤ t2.m) : t2.start i < neck := by
  rw [← GridOK.finish₂]
  rcases hi.eq_or_lt with rfl | h
  · exact GridOK.timed₂.laws.start_lt hi
  · exact (GridOK.timed₂.laws.start_lt hi).trans (GridOK.timed₂.laws.gate_lt h le_rfl)

lemma start_lt_turn (hi : i ≤ t2.m) : t2.start i < t1.gate nodeB :=
  (start_neck hi).trans (Sloop.neck_lt_launch.trans (GridOK.timed₁.laws.launch_lt GridOK.b.lt.le))

lemma start_turn : t2.start nodeV ≤ t1.gate nodeB := (start_lt_turn nodeV_le).le

lemma J_screen (hi : i ≤ t2.m) : J ⊆ (LaunchDepth.Track.screen t2) i :=
  fun _ ht => ⟨ht.1, PortEnvironment.path.mpr
    ((Fringe.le ((start_neck hi).trans Sloop.neck_lt_launch).le).trans (J_iff.mp ht).2)⟩

lemma onset_prefix : (LaunchDepth.Track.early t2) ⊆ prefixDays := by
  intro t h
  have f := toGate.mp h
  rw [GridOK.finish₂] at f
  exact toGate.mpr (f.trans_le
    (Sloop.neck_lt_launch.trans (GridOK.timed₁.laws.launch_lt GridOK.star.lt.le)).le)

variable [Calendar]

lemma gate_J (hj : j ≤ t1.m) : t1.gate j ∈ J :=
  tail_J hj (Calendar.one.short hj
    (subset_thicken (Real.exp_pos _) ⟨(GridOK.timed₁.laws.start_lt hj).le, le_rfl⟩))
    (suffixBand.mpr (.le le_rfl))

variable [Routes]

lemma launch_J : t1.launch ∈ J := by
  rw [← GridOK.timed₁.laws.start_zero]
  have g := SupplementaryPaths.Roll.ok₁ (Nat.zero_le _)
  exact g.piece_screen (g.start_piece le_rfl)

lemma start_screen (hi : i ≤ t2.m) : t2.start i ∈ (LaunchDepth.Track.screen t2) i :=
  have g := SupplementaryPaths.Roll.ok₂ hi
  g.piece_screen (g.start_piece le_rfl)

lemma watch_screen : Icc (t2.start nodeV) Slot.last ⊆
    (LaunchDepth.Track.screen t2) nodeV := fun _ h =>
  ⟨hours_ord.out (start_screen nodeV_le).1 last_mem_hours h, PortEnvironment.path.mpr (.le h.1)⟩

lemma prefix_small (ht : t ∈ prefixDays) : t < 0.31 :=
  Calendar.one.before (Routes.routes₁.to_mono GridOK.star.lt.le le_rfl ht)

lemma prefix_tick [HarmonicTransfer.FarApart]
    (ht : t ∈ prefixDays) (h : ‖s - t‖ < collar) : tick t s := by
  have one : 1 ≤ reach t := (one_le_gap ((prefix_small ht).le.trans (by norm_num))).trans
    (norm_sub_le_reach t)
  exact ⟨h, h.trans_le (le_trans (by tfast) one)⟩

end

/-! ### Pinned strip persistence -/

section
variable [GridOK] [Calendar] [BufferedCylinder.Dates] [HarmonicTransfer.FarApart]

lemma k_strip (t) : Launch.K.dial.width t ⊆ strip_width t :=
  Launch.stepK.width Launch.Strip.dial_ok _

lemma k_rate {w} (ht : t ∈ hours) (hw : w ∈ Launch.K.dial.width t) :
    ‖w‖ ≤ Real.exp (-1.089 * p.B 700) := by
  apply (Launch.K.dial_ok.width_bound ht hw).trans
  simp only [Launch.dial, Launch.light, norm_cpowN]
  tfast

lemma strip_rate {w} (ht : t ∈ hours) (hw : w ∈ strip_width t) : ‖w‖ ≤ (big 352.99)⁻¹ := by
  apply (Launch.Strip.dial_ok.width_bound ht hw).trans
  simp only [Launch.dial, Launch.light, norm_cpowN]
  tfast

lemma breadth_strip {w : 𝓡} (hw : ‖w‖ ≤ breadth t) : w ∈ strip_width t := by
  apply Launch.Strip.dial_ok.small
  apply lt_of_lt_of_le _ (Launch.Strip.dial_ok.base_le_span _)
  simp [Dial.base, Launch.dial, Launch.shade, Launch.light]
  trop [reach_pos t, hw]

lemma strip_tick {w} (ht : t ∈ hours) (hw : w ∈ strip_width t) (h : ‖s - t‖ ≤ ‖w‖) :
    tick t s :=
  have a := h.trans (Launch.Strip.dial_ok.norm_le hw)
  ⟨(a.trans_lt (Launch.Strip.dial_brief ht)).trans (by tfast),
   a.trans_lt (Launch.Strip.dial_ok.span_lt_reach _)⟩

lemma prefix_pin (hi : i ≤ t2.m) (ht : t ∈ (LaunchDepth.Track.path t2) i) (h : t ∈ prefixDays) :
    t ∈ Launch.Strip.dial.pin :=
  Launch.Strip.on_pin (Calendar.two.margin hi ht).le h

end

/-! ### Depths -/

section
variable [Depth₁]

omit [Act] [Encore] in
lemma tail_depth (hj : j ≤ t1.m) (sj : t ∈ (LaunchDepth.Track.suffixBand t1) j) :
    d₁ 0 t ≤ R₁ j :=
  Depth₁.line.suffixBand (Nat.zero_le _) hj sj

variable [GridOK]

lemma d₁_max (t) : d₁ 0 t ≤ boost 0.29 :=
  (Depth₁.line.ceiling (Nat.zero_le _) t).trans_eq GridOK.top₁

lemma launch_depth : d₁ 0 t1.launch = boost 0.29 :=
  le_antisymm (d₁_max _) (le_trans GridOK.top₁.symm.le
    (Depth₁.line.toGate le_rfl (Nat.zero_le _)
      (toGate.mpr (.le (GridOK.timed₁.laws.launch_lt (Nat.zero_le _)).le))))

end

variable [Interlude] [Depth₂]

lemma one_depth (hi : i ≤ t2.m) (t) : 1 ≤ depth i t := (Depth₂.line true).one_le hi t

lemma one_dipped (hi : i ≤ t2.m) (t) : 1 ≤ dipped i t := (Depth₂.line false).one_le hi t

lemma dipped_le (i t) : dipped i t ≤ depth i t := Depth₂.base_dist i t

lemma depth_max (hi : i ≤ t2.m) (t) : depth i t ≤ R₂ i :=
  (Depth₂.line true).ceiling hi t

lemma depth_vega (hi : i ≤ t2.m) (rear : nodeV ≤ i) (t) : depth i t ≤ vega :=
  (depth_max hi t).trans (Depth₂.gear.anti rear)

lemma depth_J (hi : i ≤ t2.m) (ht : t ∈ J) : depth i t = d₁ 0 t :=
  Depth₂.late true hi ht.2

lemma dipped_J (hi : i ≤ t2.m) (ht : t ∈ J) : dipped i t = depth i t :=
  (Depth₂.late false hi ht.2).trans (depth_J hi ht).symm

lemma tick.depth_eq (h : tick t s) (hi : i ≤ t2.m) : depth i s = depth i t :=
  (Depth₂.line true).nearby hi h.1

lemma through_t2 (hi : i ≤ t2.m) (ht : t ∈ (LaunchDepth.Track.early t2)) :
    boost 0.55 ≤ dipped i t :=
  Depth₂.endR.symm.trans_le ((Depth₂.line false).toGate hi le_rfl ht)

lemma after_t2 (hi : i ≤ t2.m) (ht : t ∈ (LaunchDepth.Track.suffixBand t2) t2.m) :
    depth i t ≤ boost 0.55 :=
  ((Depth₂.line true).suffixBand hi le_rfl ht).trans_eq Depth₂.endR

section
variable [GridOK] [HarmonicTransfer.FarApart]

lemma vega_next : big 810.95 ≤ R₂ (nodeV + 1) := by
  have e : vega = R₂ (nodeV + 1) * Real.sqrt t2.L.turns := Depth₂.gear.step nodeV_lt
  trop [vega_lo, e, GridOK.timed₂.mesh]

lemma at_V (ht : t ∈ (LaunchDepth.Track.toGate t2) (nodeV + 1)) :
    big 810.95 ≤ dipped nodeV t :=
  vega_next.trans ((Depth₂.line false).toGate (Nat.le_succ _) nodeV_lt ht)

end

section
variable [Depth₁] [GridOK]

lemma tail_B (hi : i ≤ t2.m) (ht : t ∈ hours) (sj : t ∈ (LaunchDepth.Track.suffixBand t1) nodeB) :
    t ∈ J ∧ depth i t ≤ Real.exp (4 * p.B 700 + p.S 270) :=
  have mem := tail_J GridOK.b.lt.le ht sj
  ⟨mem, (depth_J hi mem).trans_le
    ((tail_depth GridOK.b.lt.le sj).trans GridOK.b.hi)⟩

variable [Calendar] [Routes]

lemma depth_gate (hi : i ≤ t2.m) (hj : j ≤ t1.m) : depth i (t1.gate j) = R₁ j :=
  (depth_J hi (gate_J hj)).trans
    (Depth₁.line.gate Routes.routes₁ (Nat.zero_le _) hj
      (by rw [sub_self, norm_zero]; exact Real.exp_pos _))

lemma early_depth (hi : i ≤ t2.m) (ht : t ∈ hours) (early : t ∉ J) :
    boost 0.29 ≤ depth i t := by
  have le : t ≤ t1.launch := le_of_not_ge (fun h => early (J_iff.mpr ⟨ht, .le h⟩))
  rw [← launch_depth, ← depth_J hi launch_J]
  exact Depth₂.anti _ le

variable [HarmonicTransfer.FarApart]

omit [Calendar] in
lemma to_prefix (hi : i ≤ t2.m) (ht : t ∈ hours) (d : big 490 ≤ depth i t) :
    t ∈ prefixDays := by
  refine (Routes.routes₁.split nodeStar t).resolve_right fun h => ?_
  rw [depth_J hi (tail_J GridOK.star.lt.le ht h)] at d
  exact (d.trans (tail_depth GridOK.star.lt.le h)).not_gt
    (GridOK.star.hi.trans_lt (by tfast))

omit [Calendar] in
lemma deep_prefix (hi : i ≤ t2.m) (ht : t ∈ hours) (d : deep i t) :
    t ∈ prefixDays :=
  to_prefix hi ht (le_trans (by tfast) d)

lemma deep_tick (hi : i ≤ t2.m) (ht : t ∈ hours) (d : deep i t)
    (h : ‖s - t‖ ≤ (small 208)⁻¹) : tick t s :=
  prefix_tick (deep_prefix hi ht d) (h.trans_lt (by tfast))

omit [Calendar] [Routes] in
lemma dipped_late {i t} (hi : i ≤ t2.m) (ht : t ∈ hours) (le : t1.gate nodeB ≤ t) :
    t ∈ J ∧ dipped i t ≤ big 701 :=
  have b := tail_B hi ht (suffixBand.mpr (.le le))
  ⟨b.1, ((dipped_le _ _).trans b.2).trans (by tfast)⟩

variable [BufferedCylinder.Dates]

lemma rise_depth (hi : i ≤ t2.m) (hr : t ≤ Era.rise) :
    big 525 ≤ depth i t := by
  have close : ‖Era.rise - t1.gate nodeH‖ < collar := by
    rw [show t1.gate nodeH = 0.30 from Dates.gate_mark,
      Era.rise, add_sub_cancel_left, one_mul]
    tfast
  apply le_trans _ (Depth₂.anti i hr)
  have eq : depth i Era.rise = R₁ nodeH :=
    ((Depth₂.line true).nearby hi close).trans (depth_gate hi GridOK.h.lt.le)
  exact GridOK.h.lo.trans_eq eq.symm

end

/-! ### Dip -/

/-- The bit of neck-reel timing needed to use the dip estimates. -/
class DipOrder : Prop where
  start : neck < dipStart
  turn : dipStart < dipTurn
  stop : dipTurn < dipEnd

variable [DipOrder]

lemma dip_floor (hi : i ≤ t2.m) (ht : t ≤ dipEnd) : dipDepth ≤ dipped i t := by
  rw [← Depth₂.dip hi]
  rcases le_total t dipTurn with l | r
  · exact Depth₂.down _ l le_rfl l
  · exact Depth₂.up hi ⟨le_rfl, DipOrder.stop.le⟩ ⟨r, ht⟩ r

lemma depth_split (hi : i ≤ t2.m) : depth i dipEnd = splitDepth :=
  Depth₂.dock hi _ ⟨(DipOrder.turn.trans DipOrder.stop).le, le_rfl⟩

lemma dip_split (hi : i ≤ t2.m) : dipped i dipEnd = splitDepth :=
  (Depth₂.away _ _ (fun h => h.2.false)).trans (depth_split hi)

/-- Away from the exception interval, dipped depth is as good as base.
Inside we at least have the neck floor. -/
lemma dock (hi : i ≤ t2.m) (t) :
    dipped i t = depth i t ∨ depth i t = splitDepth ∧ dipDepth ≤ dipped i t := by
  by_cases ht : t ∈ Ioo dipStart dipEnd
  · exact Or.inr ⟨Depth₂.dock hi _ ⟨ht.1.le, ht.2.le⟩, dip_floor hi ht.2.le⟩
  · exact Or.inl (Depth₂.away _ _ ht)

lemma no_dip (hi : i ≤ t2.m) {t} (h : depth i t ≠ splitDepth) :
    dipped i t = depth i t :=
  (dock hi t).resolve_right (fun h' => h h'.1)

variable [GridOK]

/-- Well above split depth there is no earlier exception on this run,
including from the start to points in its backward collar. -/
lemma dipped_before (hi : i ≤ t2.m) (ht : splitDepth < dipped i t)
    (hs : s ∈ uIcc (t2.start i) t) : dipped i t ≤ dipped i s := by
  rcases mem_uIcc.mp hs with h | h
  · have le := (dipped_le i t).trans (Depth₂.anti i h.2)
    exact le.trans_eq (no_dip hi (ht.trans_le le).ne').symm
  · exact ((Depth₂.line false).ceiling hi t).trans
      ((Depth₂.line false).toGate le_rfl hi
        (toGate.mpr (.le (h.2.trans (GridOK.timed₂.laws.start_lt hi).le))))

end PressureFeedback.Atlas

namespace PressureFeedback.Atlas

open WindingPlacement Filter
theorem dipOrder : WStep (Recorded) (: DipOrder) := by
  filter_upwards
  intros
  have g := Recorded.timing
  have h := g.turn_lt.trans g.exit_lt
  exact ⟨g.first ▸ g.cut_lt g.enter_pos (g.enter_lt.trans h).le,
    g.cut_lt g.enter_lt h.le,
    g.cut_lt g.turn_lt g.exit_lt.le⟩

end PressureFeedback.Atlas

end

end OAI.MathematicalPhysics.NavierStokes
