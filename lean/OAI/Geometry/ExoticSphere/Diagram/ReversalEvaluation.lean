import OAI.Geometry.ExoticSphere.Diagram.FramedReversal
import OAI.Geometry.ExoticSphere.Disk.MarkedMatchings

/-!
The two overlap regions determine an intermediate diagram and the local evaluation terms in the
reversal comparison.
-/

namespace OAI.Geometry.ExoticSphere

set_option genInjectivity false

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Filter
open Function hiding support
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory Disk.Barrel
open Skein

open StrandType Disk.WritheRelations

lemma flies {m : Boundary} {w : BarrelFrame} (h : BoundaryGerm (.through m) w) :
    TransverseBoundary w := by
  have k := h.trans m.line_direct.boundaryGerm.symm
  intro x r i
  have e := k.filter_mono (nhds_le_nhdsSet r)
  have s : x ∈ support m.line := fun z => i (e.eq_of_nhds.trans z)
  have f := (m.line_pointFrame _).mp s
  refine ⟨m.pointFrame_disk f, ?_⟩
  have ev : ∀ᶠ v in 𝓝 (normalCoords x), v ∈ support m.pointFrame ↔ v = normalCoords x := by
    have finite := finite_range (fun i => (m.point i).val)
    have b : (support m.pointFrame).Finite :=
      finite.subset (fun _ n => let ⟨j, h⟩ := (m.pointFrame_iff _).mp n; ⟨j, h.symm⟩)
    filter_upwards [((b.sdiff (t := {normalCoords x})).isClosed.isOpen_compl.mem_nhds
      (fun h => h.2 rfl))] with v n
    exact ⟨fun a => by_contra fun r => n ⟨a, r⟩, fun h => h.symm ▸ f⟩
  filter_upwards [e, continuous_normalCoords.continuousAt.eventually ev] with y q n
  have z : y ∈ support w ↔ y ∈ support m.line := by show w y ≠ 0 ↔ _; rw [q]; rfl
  refine (z.trans ((m.line_pointFrame _).trans (show _ ↔ normalCoords y =
          normalCoords x from n))).trans ?_
  change Solid at y
  simp [normalCoords, zip2.injective.eq_iff]

lemma flat_writhe_zero {w : BarrelFrame} (k : TransverseBoundary w) (f : Flat w)
    (s : PositiveVertical w)
    (g : Solid → ℤ) : CrossingWritheCount w g 0 :=
  ⟨k, s,∅, fun _ => 0, fun _ _ h =>
    let ⟨a, m, b, n, _, lt⟩ := h
    (lt.ne ((f _ a m).trans (f _ b n).symm)).elim,
    by simp,by simp⟩

variable {M : OpenManifold 3} {o : Orientation.Field M} {d : AttachedChart o} {q : Bool}

lemma Replaces.germ [T2Space M.X] {w v} (e : Replaces d w v) :
    w =ᶠ[𝓝ˢ d.middleChart.slotᶜ] v :=
  eventually_of_mem
    ((d.chart.band coreBox_within_outerBox).compact_area.isClosed.isOpen_compl.mem_nhdsSet.mpr
    (compl_subset_compl.mpr (d.chart.within middleBox_within_outerBox coreBox_within_outerBox coreBox_within_middleBox))) (fun _ h => e h)

lemma middleChart_writhe_zero {l} (L : OrderedStrands middleBox l) {w}
    (type : ∀ p ∈ outerBox.interior, p ∉ coreBox.body → MatchesStrandsAt (d.chart.read w) l p)
    (fine : ∀ p ∈ coreBox.body, p ∈ support (d.chart.read w) →
      p.2 = 0 ∧ 0 < d.chart.read w p Diagram.vertical 0) (g) :
    CrossingWritheCount (d.middleChart.read w) g 0 := by
  apply flat_writhe_zero (flies (d.chart.hem_through middleBox_within_outerBox L
        coreBox.compact_body.isClosed coreBox_within_middleBox type))

  · intro p h m
    have n := (d.chart.trace_supp middleBox_within_outerBox w h).mp m
    apply (AxialBox.planar (B := middleBox)).mp
    by_cases k : middleBox.place p ∈ coreBox.body
    · exact (fine _ k n).1
    exact (type _ (middleBox_within_outerBox ((middleBox.place_body p).mpr h)) k).flat n
  · intro p h m
    have n := (d.chart.trace_supp middleBox_within_outerBox w h).mp m
    apply d.chart.trace_vertical middleBox_within_outerBox w h
    by_cases k : middleBox.place p ∈ coreBox.body
    · exact (fine _ k n).2
    exact (type _ (middleBox_within_outerBox ((middleBox.place_body p).mpr h)) k).vertical n

section Writhe
variable [T2Space M.X] {s : ExteriorSupport d q}

lemma ExteriorSupport.initial_writhe_zero (s : ExteriorSupport d q) :
    WritheCount d.middleChart s.initial 0 := by
  left
  rw [show combinedFrame s.initial = s.originalFrame from add_zero _]
  exact middleChart_writhe_zero (middle_ordered q) (fun _ h _ => s.type_originalFrame h)
    (fun _ k m => ⟨(s.type_originalFrame (coreBox_within_outerBox k)).flat m, (s.type_originalFrame (coreBox_within_outerBox k)).vertical m⟩) _

lemma ReversedPatch.revision_writhe_zero (r : ReversedPatch s) :
    WritheCount d.middleChart r.correctedDiagram 0 := by
  have L : OrderedStrands middleBox (red :: lanes q false) :=
    ⟨by cases q <;> norm_num [lanes,topLane,y],
      fun j _ => by
        change |j.y-0| < 13/20; rw [sub_zero]; exact j.abs_y.trans (by norm_num)⟩
  left
  rw [show combinedFrame r.correctedDiagram = d.coil.strand red + r.b from add_comm ..]
  apply middleChart_writhe_zero L (fun p h m =>
    (TubeAttachment.read red d.tubeAttachment h).append (r.type_out h m) h r.apartRed)

  intro p k
  have h := coreBox_within_outerBox k
  have z : d.chart.f p ∉ support (d.coil.strand red) := by
    intro m
    obtain ⟨j, i, o⟩ :=
      (TubeAttachment.read red d.tubeAttachment h).present.mp ((d.chart.supp_iff h _).mpr m)
    obtain rfl := List.mem_singleton.mp i
    have n := coreBox_normal_bound k
    rw [o, atX, normalCoord_level, norm_y] at n
    norm_num [y] at n
  have e : d.chart.read (d.coil.strand red + r.b) p = d.chart.read r.b p :=
    pullFrame_mono (by rw [Pi.add_apply, zero_of_off z, zero_add])
  change d.chart.read _ _ ≠ 0 → _
  rw [e]
  exact fun m => ⟨r.flat _ h m, r.vertical _ h m⟩

lemma ExteriorSupport.writheRelation_unchanged (s : ExteriorSupport d q) :
    WritheRelation o s.unchangedFrame.correctedDiagram s.initial 0 := by
  let m : ColoredLink M :=
    ⟨d.coil.strand (low false), d.coil.strand red, d.coil.tidy _, d.coil.tidy _, d.coil.disjoint (by norm_num [meridianOffset])⟩
  let n := ColoredLink.blueLink (d.coil.strand (low true)) (d.coil.tidy _)
  let k := ColoredLink.blueLink s.exterior s.tidy
  have i : Disjoint m.s k.s := (ColoredLink.blueLink_s ..).symm ▸
    (s.sideSign (low false)).union_left (s.sideSign red)
  have j : Disjoint n.s k.s := by
    simpa only [n, k, ColoredLink.blueLink_s] using s.sideSign (low true)
  rw [show s.unchangedFrame.correctedDiagram = m.union k i from ColoredLink.ext rfl
      (add_zero _).symm,
      show s.initial = n.union k j from ColoredLink.ext rfl (add_zero _).symm]
  refine WritheRelation.strandExchange (f := d.coil.f) (r := 0) (t := 1/2) ?_

  exact ⟨fun _ => d.coil.pos,d.coil.inj,by norm_num,by norm_num,by norm_num,
    by simpa only [k,ColoredLink.blueLink_s] using s.avoid.symm,
    d.coil.coilAt (low false).safe false, d.coil.coilAt red.safe true, d.coil.coilAt (low true).safe true, rfl⟩

lemma ReversedPatch.writheRelation_corrected (r : ReversedPatch s) :
    WritheRelation o r.correctedDiagram s.initial 0 :=
  (WritheRelation.replaceInChart (m := r.correctedDiagram) (n := s.unchangedFrame.correctedDiagram)
      d.middleChart ⟨r.eqn.germ, .rfl⟩ r.revision_writhe_zero
      s.unchangedFrame.revision_writhe_zero).trans s.writheRelation_unchanged

end Writhe

open Disk.CouponChart
namespace AttachedChart
variable (d : AttachedChart o)

def normalOffset (x : M.X) := d.coil.normalCoord x - red.center

abbrev coilNeighborhood := {x ∈ d.coil.image | ‖d.normalOffset x‖ ≤ 1/5}

lemma normalOffset_smoothAt {x} (m : x ∈ d.coil.image) :
    SmoothAt M (TangleCategory.Euclidean 2) d.normalOffset x :=
  (d.coil.normalCoord_smoothAt m).sub (smoothAt_const _)

lemma normalOffset_d {x} (m : x ∈ d.coil.image) :
    derivAt M (TangleCategory.Euclidean 2) d.normalOffset x = derivAt M
      (TangleCategory.Euclidean 2) d.coil.normalCoord x :=
  ((d.coil.normalCoord_smoothAt m).d_sub (smoothAt_const _)).trans (by erw [d_const, sub_zero]; rfl)

lemma coilNeighborhood_inside {x} (m : x ∈ d.coil.image) (h : ‖d.normalOffset x‖ ≤ 1/10) :
    x ∈ interior d.coilNeighborhood := by
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [d.coil.open_image.mem_nhds m,
    (d.normalOffset_smoothAt m).continuous.norm.eventually (eventually_lt_nhds (h.trans_lt (by norm_num : (1/10:ℝ)<1/5)))]
    with y k i using ⟨k, i.le⟩

lemma red_norm : ‖red.center‖ = 1/2 := (coil_norm _).trans (by norm_num [meridianOffset])

lemma coilNeighborhood_compact : IsCompact d.coilNeighborhood := by
  let K : Set SolidTorusChart.X := (univ : Set Circle) ×ˢ Metric.closedBall red.center (1/5)
  have k : IsCompact K := isCompact_univ.prod (isCompact_closedBall ..)
  have sub : K ⊆ coilBore := by
    rintro ⟨z, v⟩ ⟨_, h⟩
    change _ ∈ Metric.closedBall _ _ at h
    rw [Metric.mem_closedBall, dist_eq_norm] at h
    change ‖v‖ < 1
    linarith [norm_le_norm_sub_add v red.center, red_norm]
  have e : d.coilNeighborhood = d.coil.f '' K := by
    apply Subset.antisymm
    · rintro _ ⟨⟨z, m, rfl⟩, h⟩
      rw [normalOffset, d.coil.normalCoord_f m] at h
      exact ⟨z, ⟨trivial, Metric.mem_closedBall.mpr ((dist_eq_norm ..).trans_le h)⟩, rfl⟩
    rintro _ ⟨z, h, rfl⟩
    refine ⟨⟨_, sub h, rfl⟩, ?_⟩
    rw [normalOffset, d.coil.normalCoord_f (sub h), ← dist_eq_norm]
    exact Metric.mem_closedBall.mp h.2
  rw [e]
  exact k.image_of_continuousOn fun _ m =>
    (d.coil.localDiffeomorph (sub m)).continuous.continuousWithinAt

lemma realizes_marking : DefiningMap M (d.coil.strand red) d.normalOffset := by
  intro x k
  obtain ⟨m, e⟩ := (d.coil.strand_mem ..).mp k
  refine ⟨d.normalOffset_smoothAt m, sub_eq_zero.mpr e, ?_⟩
  rw [d.normalOffset_d m]
  change _ = level d.coil.normalCoord d.coil.image 1 red.center x
  rw [level_here m e, one_smul]

lemma stop : AlignedChart d.normalOffset d.coilNeighborhood (1/10) d.markingChart := by
  have pos (p) (m : p ∈ barrel) : toCoil false (markingBox.place p) ∈ coilBore := by
    rw [toCoil_bore]
    apply (AxialBox.dist_tri _ markingBox.lateralCenter _).trans_lt
    have s := ((markingBox.place_body p).mpr m).2
    exact lt_of_le_of_lt (add_le_add_left s _) (by norm_num [markingBox, rowHeight, sideSign])
  have entry : ∀ᶠ p in 𝓝ˢ barrel,
      d.markingChart.f p ∈ d.coil.image ∧ d.normalOffset (d.markingChart.f p) = (1/10 : ℝ) • radial p := by
    apply mem_nhdsSet_iff_forall.mpr
    intro p m
    have t := (markingBox.smoothAt p).continuous
    filter_upwards [t (outerBox.open_interior.mem_nhds (markingBox_within_outerBox
            ((markingBox.place_body p).mpr m))),
      t (LocalDiffeoAt.continuous ((toCoil_pos false).regular _) (open_coil.mem_nhds (pos p m)))]
      with q i j
    change d.chart.f (markingBox.place q) ∈ _ ∧ d.normalOffset (d.chart.f (markingBox.place q)) = _
    rw [(d.tubeAttachment _ i _ j).mpr rfl, normalOffset, d.coil.normalCoord_f j]
    refine ⟨⟨_, j, rfl⟩, ?_⟩

    change gauge false _ - _ = _
    rw [gauge_mk]
    ext i; fin_cases i <;>
      simp [markingBox, AxialBox.place, rowHeight, sideSign, StrandType.center, meridianOffset, coilPlane, radial, zip2_fst, zip2_snd] <;> ring
  refine ⟨?_, entry.mono fun _ h => h.2⟩
  rintro _ ⟨p, m, rfl⟩
  obtain ⟨i, e⟩ := subset_of_mem_nhdsSet entry m
  have a : quarterTurn (radial p) = normalCoords p := by
    simp [quarterTurn_apply, radial, zip2_fst, zip2_snd, normalCoords]
  have b := m.2
  rw [← a, norm_rotateNormal] at b
  apply d.coilNeighborhood_inside i
  rw [e, norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith

lemma normalOffset_level {v : Skein.Euclidean 2} (h : ‖v‖ ≤ 1/5)
    {w} (e : v + red.center = w) (a) :
    level d.normalOffset d.coilNeighborhood a v = level d.coil.normalCoord d.coil.image a w := by
  classical
  subst w
  funext x
  unfold level
  by_cases k : x ∈ d.coil.image ∧ d.coil.normalCoord x = v + red.center
  · have b : d.normalOffset x = v := sub_eq_iff_eq_add.mpr k.2
    rw [ite_eq_left k, ite_eq_left ⟨⟨k.1, b.symm ▸ h⟩, b⟩, d.normalOffset_d k.1]
  · rw [ite_eq_right k, ite_eq_right (fun ⟨m, b⟩ => k ⟨m.1, sub_eq_iff_eq_add.mp b⟩)]

lemma twins_eq : doubleStrand d.normalOffset d.coilNeighborhood (1/10) = ReversedPatch.pair d := by
  have size (i) : ‖(1/10 : ℝ) • offset i‖ ≤ 1/5 :=
    (offset_short (by norm_num : (0 : ℝ) < 1/10) i).trans (by norm_num)
  unfold doubleStrand strand
  rw [show (1/10:ℝ)⁻¹ = 10 by norm_num,
      d.normalOffset_level (w := (doublet false).center) (size 0),
      d.normalOffset_level (w := (doublet true).center) (size 1)]
  · rfl
  all_goals
    ext i; fin_cases i <;>
      norm_num [offset, strandY, StrandType.center, meridianOffset, coilPlane, zip2_fst, zip2_snd]

end AttachedChart

namespace ReversedPatch
variable [T2Space M.X] {s : ExteriorSupport d q} (r : ReversedPatch s)

lemma window : TubularNeighborhood r.correctedDiagram d.normalOffset d.coilNeighborhood where
  definingMap := d.realizes_marking
  compact := d.coilNeighborhood_compact
  inside := fun x h =>
    d.coilNeighborhood_inside (d.coil.strand_image red h) (by
      rw [(d.realizes_marking x h).zero]; norm_num)
  away := Set.disjoint_left.mpr (by
    intro x m
    have n := (PiLp.norm_apply_le (d.normalOffset x) 1).trans m.2
    rw [AttachedChart.normalOffset] at n
    change |d.coil.normalCoord x 1 - 1/2| ≤ 1/5 at n
    exact r.avoid m.1 (by linarith [(abs_le.mp n).1]))
  zero x m e := (d.coil.strand_mem red x).mpr ⟨m.1, sub_eq_zero.mp e⟩
  smoothAt _ m := d.normalOffset_smoothAt m.1
  surj _ m := by rw [d.normalOffset_d m.1]; exact d.coil.surj m.1

lemma terminal :
    CompletePresentation r.correctedDiagram (fun _ : Unit => d.markingChart) r.correctedFrame := by
  have st :
      SeparatedCharts r.correctedDiagram d.normalOffset d.coilNeighborhood (1/10)
        (fun _ : Unit => d.markingChart) :=
    ⟨⟨r.window, by norm_num, fun _ m => d.coilNeighborhood_inside m.1⟩,
     fun _ _ n => False.elim (n (Subsingleton.elim ..)),
     fun _ => d.stop⟩
  refine ⟨?_, _, _, _, st, ?_⟩
  · have pc : IsPreconnected (support r.correctedDiagram.red) := by
      change IsPreconnected (support (d.coil.strand red))
      rw [d.coil.support]
      exact (d.coil.normalCoord_range red.safe).2.isPreconnected
    intro _ m
    exact ⟨(), pc.subset_connectedComponentIn m Subset.rfl (d.stop.center r.window)⟩
  rw [parallelFrame, d.twins_eq, add_comm]
  rfl

end ReversedPatch

end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

set_option genInjectivity false

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace Diagram.LocalCrossings
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Set Filter
open Function hiding support
open Skein.FramedFamily Skein.FramedCurve
open scoped _root_.Manifold ContDiff _root_.Topology

open Skein.TangleCategory Disk.Barrel
open Skein

open Disk.WritheRelations StrandType

variable {M : OpenManifold 3} {o : Orientation.Field M} {d : AttachedChart o} {q : Bool}

namespace ReversedPatch

variable {s : ExteriorSupport d q} (r : ReversedPatch s)

open Classical in
def seam : Frame M :=
  fun x => if x ∈ d.transitionChart.slot then s.originalFrame x else r.correctedFrame x

section germ

lemma seam_inside {x} (m : x ∈ d.transitionChart.slot) :
    r.seam =ᶠ[𝓝 x] s.originalFrame :=
  eventually_of_mem (d.transitionChart.open_slot.mem_nhds m) (fun _ h => ite_eq_left h)

variable [T2Space M.X]

lemma seam_out {x} (m : x ∉ d.transitionChart.area) :
    r.seam =ᶠ[𝓝 x] r.correctedFrame :=
  eventually_of_mem (d.transitionChart.compact_area.isClosed.isOpen_compl.mem_nhds m)
    (fun _ h => ite_eq_right fun a => h (d.transitionChart.subset_area a))

lemma seam_germ {x} (m : x ∉ d.transitionChart.slot)
    (clear : ∀ j : StrandType, j.isUpper = false → x ∉ support (d.coil.strand j)) :
    r.seam =ᶠ[𝓝 x] s.originalFrame := by
  have z (j : StrandType) (h : j.isUpper = false) : d.coil.strand j =ᶠ[𝓝 x] 0 :=
    eventually_of_mem ((d.coil.tidy j).compact.isClosed.isOpen_compl.mem_nhds (clear j h))
      (fun _ n => zero_of_off n)
  have b : x ∉ d.middleChart.slot :=
    fun n => m (d.chart.within transitionBox_within_outerBox middleBox_within_outerBox middleBox_within_transitionBox (d.middleChart.subset_area n))
  filter_upwards [r.eqn.germ.filter_mono (nhds_le_nhdsSet b),
    z (low true) rfl, z (low false) rfl,
    z (doublet false) rfl, z (doublet true) rfl] with y e a b c f
  rw [seam]
  split
  · rfl
  rw [ExteriorSupport.originalFrame, ExteriorSupport.strandFrame, correctedFrame, pair,
      Pi.add_apply, Pi.add_apply, Pi.add_apply, c, f, a, e,
      ExteriorSupport.negativeFrame, ExteriorSupport.strandFrame, Pi.add_apply, b]
  simp

lemma seam_l {x} (n : x ∉ d.longChart.slot) : r.seam =ᶠ[𝓝 x] s.originalFrame := by
  by_cases m : x ∈ d.transitionChart.slot
  · exact r.seam_inside m
  exact r.seam_germ m (fun j _ h => n ((d.covered j h).resolve_left m))

lemma seam_nice (x) (n : x ∈ exterior d.endChart) : RegularFrameAt M r.seam x := by
  by_cases k : x ∈ d.transitionChart.area
  swap
  · exact (r.terminal.tidy.frameRegularity x).congr (r.seam_out k).symm
  refine ((s.tidy_strandFrame true).frameRegularity x).congr (.symm ?_)
  by_cases m : x ∈ d.transitionChart.slot
  · exact r.seam_inside m
  apply r.seam_germ m
  rw [AttachedChart.transitionChart, d.chart.area] at k
  obtain ⟨p, k, rfl⟩ := k
  intro j l v
  have i := transitionBox_within_outerBox k
  have h : TubeAttachment d.chart d.coil j.isUpper := by rw [l]; exact d.tubeAttachment
  obtain ⟨a, aj, o⟩ := (TubeAttachment.read j h i).present.mp ((d.chart.supp_iff i _).mpr v)
  obtain rfl : a = j := List.mem_singleton.mp aj
  have narrow : AxialBox.dist 0 p < 7/10 := by
    rw [o, atX, AxialBox.dist_point, sub_zero]
    exact a.abs_y.trans (by norm_num)
  have eq : |axisCoord p| = 7/10 := by
    have : ¬ (|axisCoord p - transitionBox.axialCenter| < transitionBox.halfLength) :=
      fun z => m ((d.chart.mem_slot transitionBox_within_outerBox i).mpr ⟨z, narrow⟩)
    simpa [transitionBox] using k.1.antisymm (not_lt.mp this)
  obtain ⟨e, hx⟩ : ∃ e, axisCoord p = (endBox e).axialCenter := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 7/10)).mp eq with z|z
    · exact ⟨true, z⟩
    exact ⟨false, z⟩

  apply exterior_iff.mp n e
  apply (d.chart.mem_slot (endBox_within_outerBox e) i).mpr
  constructor
  · rw [hx, sub_self, abs_zero]; exact (endBox e).halfLength_pos
  · rw [o, atX, AxialBox.dist_point]
    exact (a.not_topbar (by rintro rfl; contradiction)).trans (by norm_num [endBox])

lemma seam_small : r.seam =ᶠ[cocompact M.X] 0 :=
  eventually_of_mem (mem_cocompact.mpr
    ⟨_, d.transitionChart.compact_area.union r.terminal.tidy.compact, Subset.rfl⟩)
    (fun _ m =>
      (r.seam_out (fun h => m (.inl h))).eq_of_nhds.trans
        (zero_of_off fun h => m (.inr h)))

end germ

abbrev strands (q wide : Bool) := if wide then resolutionLaws q else lanes q true

def inOuterBand (x : ℝ) : Bool := decide (7/10 ≤ |x|)

def inLongBox (x : ℝ) : Bool := decide (|x-2| ≤ 13/10)

lemma field_type {p} (h : p ∈ outerBox.interior) :
    MatchesStrandsAt (d.chart.read r.seam) (strands q (inOuterBand (axisCoord p))) p := by
  by_cases k : d.chart.f p ∈ d.transitionChart.slot
  · have t := (d.chart.mem_slot transitionBox_within_outerBox h).mp k
    have hx : |axisCoord p| < 7/10 := by simpa [transitionBox] using t.1
    rw [inOuterBand, decide_eq_false hx.not_ge]
    exact (s.type_originalFrame h).congr (pullFrame_mono (by rw [seam, ite_eq_left k]))
  have off : p ∉ coreBox.body := fun j => k ((d.chart.mem_slot transitionBox_within_outerBox h).mpr (middleBox_within_transitionBox.trans coreBox_within_middleBox <| j))

  apply MatchesStrandsAt.switch ((r.type_proof h off).congr
      (pullFrame_mono (by rw [seam, ite_eq_right k])))
  intro j z
  by_cases hx : 7/10 ≤ |axisCoord p|
  · rw [inOuterBand, decide_eq_true hx]
    rfl
  exfalso
  apply k
  apply (d.chart.mem_slot transitionBox_within_outerBox h).mpr
  refine ⟨by simpa [transitionBox] using not_le.mp hx, ?_⟩
  rw [z, atX, AxialBox.dist_point]
  simp only [transitionBox, sub_zero]
  exact j.abs_y.trans (by norm_num)

lemma longChart_strands {p} (h : p ∈ outerLongBox.interior) :
    MatchesStrandsAt (d.lanes.read r.seam) (strands false (inLongBox (axisCoord p))) p := by
  by_cases k : d.lanes.f p ∈ d.transitionChart.slot
  · rw [inLongBox, decide_eq_false ((d.mem_transitionSlot_iff h).mp k).not_ge]
    exact (s.longChart_originalFrame h).congr (pullFrame_mono (by rw [seam, ite_eq_left k]))
  rw [inLongBox, decide_eq_true (not_lt.mp (mt (d.mem_transitionSlot_iff h).mpr k))]
  exact (r.longChart_correctedFrame h).congr (pullFrame_mono (by rw [seam, ite_eq_right k]))

lemma wide_lowerStrands (q wide : Bool) : strands q wide = lowerStrands wide ++ topLane q := by
  cases wide <;> rfl

lemma nearby (e : Bool) {x : ℝ} (h : |x-(endBox e).axialCenter| < 1/10) :
    x ≤ (endBox e).axialCenter ∧ inOuterBand x = (!e) ∨ (endBox e).axialCenter ≤ x ∧ inOuterBand x =
      e := by
  cases e
  · change |x - -(7/10)| < 1/10 at h
    obtain ⟨_, _⟩ := abs_lt.mp h
    rw [inOuterBand, abs_of_neg (by linarith : x < 0)]
    by_cases k : 7/10 ≤ -x
    · exact .inl ⟨le_neg.mp k, decide_eq_true k⟩
    · exact .inr ⟨show -(7/10) ≤ x by linarith, decide_eq_false k⟩
  change |x-7/10| < 1/10 at h
  obtain ⟨_, _⟩ := abs_lt.mp h
  rw [inOuterBand, abs_of_pos (by linarith : 0 < x)]
  by_cases k : 7/10 ≤ x
  · exact .inr ⟨k, decide_eq_true k⟩
  · exact .inl ⟨(not_le.mp k).le, decide_eq_false k⟩

lemma seam_load : DisjointSlots endPort d.endChart r.seam where
  apart _ _ n := d.chart.sep _ _ (endBoxes_disjoint n)
  hems e := by
    apply d.chart.hem _ (end_ordered e (!e)) (end_ordered e e)
    intro p m
    have hx : |axisCoord p-(endBox e).axialCenter| < 1/10 := m.1.1.trans_lt (by norm_num [endBox])
    have hy : AxialBox.dist (endBox e).lateralCenter p < 1/10 :=
      m.1.2.trans_lt (by norm_num [endBox])

    filter_upwards [outerBox.open_interior.mem_nhds (endBox_within_outerBox e m.1),
      (continuous_axisCoord.sub continuous_const).abs.continuousAt.eventually (eventually_lt_nhds hx),
      (continuous_normalCoords.sub continuous_const).norm.continuousAt.eventually (eventually_lt_nhds hy)]
      with z i x y
    have k :
        MatchesStrandsAt (d.chart.read r.seam) (lowerStrands (inOuterBand (axisCoord z))) z := by
      refine (r.field_type i).switch (fun j o => ?_)
      rw [wide_lowerStrands, List.mem_append, or_iff_left]
      intro a
      obtain ⟨_, rfl⟩ := mem_top.mp a
      have l : AxialBox.dist (endBox e).lateralCenter z < 1/10 := y
      rw [o, atX, AxialBox.dist_point] at l
      norm_num [StrandType.y, endBox] at l
    rcases nearby e x with ⟨a,b⟩|⟨a,b⟩ <;> rw [b] at k
    · exact .inl ⟨a, k⟩
    exact .inr ⟨a, k⟩

end ReversedPatch

lemma OrderedStrands.signs {B : AxialBox} {l : List StrandType} (h : OrderedStrands B l) :
    h.mouth.signs = l.map sign := by
  unfold Boundary.signs
  rw [funext h.sideSign]
  change List.ofFn (sign ∘ l.get) = _
  rw [← List.map_ofFn, List.ofFn_get]

lemma OrderedStrands.charge_eq_signedSum {B : AxialBox} {l : List StrandType}
    (h : OrderedStrands B l) :
    h.mouth.charge = SignedDisk.charge ((l.map sign).map SignedDisk.SignedPoint.single) := by
  rw [← h.signs, Boundary.signs, List.map_ofFn]
  rfl

open Disk.Matching

def endColors : Bool → Type
  | false => Unit
  | true => Empty

def edges (wide u v : Bool) := if wide then [v, v, u] else [u]

abbrev endColoring (e : Bool) : Coloring (endColors e) where
  color := Bool × Bool
  west z := edges (!e) z.1 z.2
  east z := edges e z.1 z.2
  mark _ z := z.2

lemma endColoring_tl (e) : (endColoring e).TemperleyLieb := by
  let s : Pairing (endColors e) :=
    ⟨Bool, edges (!e) false true, edges e false true, fun _ => true⟩
  refine ⟨s, s.noncrossing_of (inferInstanceAs (Finite Bool)) ?_ ?_, ?_⟩
  · intro a; change Bool at a; cases e <;> cases a <;> decide
  · intro _ _ f; cases e <;> simp [s, edges, Pairing.alternatingProduct]

  · let f : Bool × Bool ≃ (Bool → Bool) :=
      ⟨fun z b => if b then z.2 else z.1,
       fun g => (g false, g true),
       fun _ => rfl,
       fun _ => funext (by intro b; cases b <;> rfl)⟩
    exact ⟨⟨f, fun _ => by cases e <;> rfl,fun _ => by cases e <;> rfl,
      fun _ _ => rfl⟩⟩

lemma endColoring_fits (e) : (markedMatching (endColoring e)).Fits (endPort e) := by
  refine ⟨?_, endColoring_tl e, ⟨?_, ?_⟩, ?_⟩
  · cases e
    · exact inferInstanceAs (Finite Unit)
    · exact inferInstanceAs (Finite Empty)
  · intro _; cases e <;> rfl
  · intro _; cases e <;> rfl
  · change (end_ordered _ _).mouth.charge = (end_ordered _ _).mouth.charge
    rw [OrderedStrands.charge_eq_signedSum, OrderedStrands.charge_eq_signedSum]
    cases e <;> rfl

variable {s : ExteriorSupport d q}

/-- A filled frame between the two copies. -/
structure FilledResolution (r : ReversedPatch s) (w : Frame M) : Prop where
  tidy : CompactFraming M w
  evaluation : DisjointSlots endPort d.endChart w
  ext : w =ᶠ[𝓝ˢ (exterior d.endChart)] r.seam

lemma ReversedPatch.bind [T2Space M.X] (F : Realizability) (r : ReversedPatch s) :
    ∃ w, FilledResolution r w :=
  let ⟨w, e, l, t⟩ :=
    r.seam_load.exists_frame_extension r.seam_nice r.seam_small (fun i => F (endColoring_fits i).2)
  ⟨w, t, l, e⟩

lemma hem_exterior {c : Chart o} {p w v}
    (e : ∀ x ∈ rim, w =ᶠ[𝓝 (c.f x)] v) (h : c.boundaryGerm p v) :
    c.boundaryGerm p w := by
  refine EventuallyEq.trans ?_ h
  apply mem_nhdsSet_iff_forall.mpr
  intro x m
  filter_upwards [(c.regular m.1).continuous.eventually (e x m)]
    with y z using pullFrame_mono z

lemma boundary_outside_slot {c : Chart o} {p} (m : p ∈ rim) : c.f p ∉ c.slot :=
  mt (c.mem_slot m.1).mp m.2

namespace FilledResolution
variable {r : ReversedPatch s} {w} (z : FilledResolution r w)

section
variable [T2Space M.X]
include z

lemma outside_l {x} (m : x ∉ d.longChart.slot) :
    w =ᶠ[𝓝 x] s.originalFrame :=
  have k : x ∈ exterior d.endChart :=
    exterior_iff.mpr (fun e i => m (d.endChart_in_l e ((d.endChart e).subset_area i)))
  (z.ext.filter_mono (nhds_le_nhdsSet k)).trans (r.seam_l m)

lemma outside_g {x} (m : x ∉ d.innerChart.slot) :
    w =ᶠ[𝓝 x] r.correctedFrame := by
  have k : x ∈ exterior d.endChart :=
    exterior_iff.mpr (fun e i => m (d.chart.within innerBox_within_outerBox _ (endBox_within_innerBox e)
      ((d.endChart e).subset_area i)))
  exact (z.ext.filter_mono (nhds_le_nhdsSet k)).trans
    (r.seam_out (fun i => m (d.chart.within innerBox_within_outerBox transitionBox_within_outerBox transitionBox_within_innerBox i)))

lemma d_hem : d.middleChart.boundaryGerm (middlePort q) w :=
  hem_exterior
    (fun _ m => z.outside_l <| fun n =>
      Set.disjoint_left.mp d.d_l ⟨_, m.1, rfl⟩ (d.longChart.subset_area n))
    s.d_hem

lemma g_hem : d.innerChart.boundaryGerm (innerPort q) w :=
  hem_exterior (fun _ m => z.outside_g (boundary_outside_slot m)) r.field_hem

lemma l_hem : d.longChart.boundaryGerm longPort w :=
  hem_exterior (fun _ m => z.outside_l (boundary_outside_slot m)) s.l_hem

end

open ReversedPatch
include z

lemma field {p} (h : p ∈ outerBox.interior) (n : ∀ e, p ∉ (endBox e).interior) :
    MatchesStrandsAt (d.chart.read w) (strands q (inOuterBand (axisCoord p))) p :=
  (r.field_type h).congr (pullFrame_mono
    (subset_of_mem_nhdsSet z.ext.symm
      (exterior_iff.mpr fun e i => n e ((d.chart.mem_slot _ h).mp i))))

lemma strands_in_longChart {p} (h : p ∈ outerLongBox.interior)
    (n : ∀ e, p ∉ (longEndBox e).interior) :
    MatchesStrandsAt (d.lanes.read w) (strands false (inLongBox (axisCoord p))) p := by
  refine (r.longChart_strands h).congr (pullFrame_mono (subset_of_mem_nhdsSet z.ext.symm ?_))
  apply exterior_iff.mpr
  intro e
  rw [d.endChart_slot]; exact mt (d.lanes.mem_slot _ h).mp (n e)

end FilledResolution

end Diagram.LocalCrossings

end

end OAI.Geometry.ExoticSphere
