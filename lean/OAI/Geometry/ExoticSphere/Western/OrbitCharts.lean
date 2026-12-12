import OAI.Geometry.ExoticSphere.Decomposition.TrimmedSurface
import OAI.Geometry.ExoticSphere.PageFibration.PageSections
import OAI.Geometry.ExoticSphere.Western.NodeCoordinates

/-!
Orbit charts on the product and cable pieces agree along the node collar. The cable chart on the
branched side extends to the exceptional fiber.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Western.PageCharts.Coordinates
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Manifold.Surface hiding logPolar
open Set Function Filter _root_.Topology
open Decomposition Skein.FramedFamily
open scoped ContDiff
open Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts Pages.PlanarCurves
open Manifold.PlanarIsotopy hiding liftAngle
open Skein.FramedCurve
open PageFibration PageFibration.PuncturedDisk

open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing Lattice.AttachingRegions
open Decomposition.Seams hiding fiberAction
open Decomposition.Western
open Decomposition.Western hiding pantsVertex cablePiece

namespace BranchPoint

def profile : BranchProfile FillingChart.radius :=
  Classical.choice (exists_branchProfile FillingChart.radius_positive (FillingChart.radius_pos _))

def diskCoord (z : ℂ) : VertexCharge.orientedOpenDisk.X :=
  if h : ‖z‖ < 1 then ⟨z, h⟩ else VertexCharge.diskCenter

lemma diskCoord_val {z : ℂ} (h : ‖z‖ < 1) : (diskCoord z).val = z := by
  rw [diskCoord, dite_eq_left h]

lemma diskCoord_pos {z : ℂ} (h : ‖z‖ < 1) :
    Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.complexOrientation
      VertexCharge.orientedOpenDisk.orientation diskCoord z :=
  (VertexCharge.positive_disk.pointwise _).of_comp_left Subtype.val_injective
    (((Manifold.Orientation.PreservesOrientation.identity
            Manifold.Orientation.complexOrientation).pointwise _).germ
      (by filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h]
        with x hx using (diskCoord_val hx).symm))

abbrev branchedInterior := pieceInterior false true

def fillingChart (p : Circle × ℂ) : branchedInterior.X :=
  (FillingChart.chart false).f (p.1, diskCoord p.2)

lemma fillingChart_pos (p : Circle × ℂ) (h : ‖p.2‖ < 1) :
    Manifold.Orientation.PreservesOrientationAt orbit.neg branchedInterior.orientation
      BranchPoint.fillingChart p :=
  ((((Manifold.Orientation.PreservesOrientation.identity
          Manifold.Orientation.circleOrientation).pointwise _).prod (diskCoord_pos h)).comp
    ((FillingChart.chart false).preservesOrientation.pointwise _)).negL

lemma fillingChart_inj {p q} (h : ‖p.2‖ < 1) (k : ‖q.2‖ < 1)
    (e : BranchPoint.fillingChart p = BranchPoint.fillingChart q) : p = q := by
  obtain ⟨a, b⟩ := Prod.mk.inj ((FillingChart.chart false).inj e)
  exact Prod.ext a (by rw [← diskCoord_val h, ← diskCoord_val k, b])

lemma fillingChart_of (p : VertexCharge.diskBundle.X) :
    BranchPoint.fillingChart (p.1, p.2.val) = (FillingChart.chart false).f p := by
  rw [BranchPoint.fillingChart]
  congr 1
  exact Prod.ext rfl (Subtype.ext (diskCoord_val p.2.2))

def unfilledRegion : Set branchedInterior.X := range (unfilledPart (cableVertex false)).inside

def innerScale := FillingChart.radius 0

lemma innerScale_pos : 0 < innerScale := FillingChart.radius_pos _

lemma innerScale_lt : innerScale < 1 := FillingChart.radius_lt zero_lt_one

lemma fillingChart_unfilledRegion {p} (h : ‖p.2‖ ≤ innerScale) :
    BranchPoint.fillingChart p ∉ unfilledRegion := by
  rw [BranchPoint.unfilledRegion, raw_fill]
  exact FillingChart.chart_unfilled false (p.1, diskCoord p.2) (by rw [diskCoord_val (h.trans_lt innerScale_lt)]; exact h)

lemma fillingChart_cuspAngle {p} (h : ‖p.2‖ ≤ innerScale) :
    cuspAngle false (cableInclusion false (BranchPoint.fillingChart p)) = p.1 := by
  obtain ⟨x, e⟩ := FillingChart.capModel_range (p.1, diskCoord p.2)
    (by rw [diskCoord_val (h.trans_lt innerScale_lt)]; exact h)
  rw [BranchPoint.fillingChart, ← e]
  exact (cuspAngle_solidInCable x).trans (congrArg Prod.fst e)

lemma fillingChart_onto {v} (h : v ∉ BranchPoint.unfilledRegion) :
    ∃ p, ‖p.2‖ ≤ innerScale ∧ BranchPoint.fillingChart p = v := by
  rw [BranchPoint.unfilledRegion, raw_fill] at h
  obtain ⟨x, rfl⟩ := (FillingChart.capModel_fill_cover false v).resolve_left h
  exact ⟨_, fillingRadius_le x, fillingChart_of _⟩

def extendedChart (p : Circle × ℂ) :=
  if ‖p.2‖ ≤ transitionRadius then BranchPoint.fillingChart (profile.branchedCoords p) else
    unfilledChart false true p

lemma extendedChart_transitionRadius {p} (h : ‖p.2‖ ≤ transitionRadius) :
    extendedChart p = BranchPoint.fillingChart (profile.branchedCoords p) :=
  ite_eq_left h

lemma extendedChart_unfilledChart {p} (h : transitionRadius < ‖p.2‖) :
    extendedChart p = unfilledChart false true p :=
  ite_eq_right (not_le.mpr h)

lemma extendedChart_puncturedDomain {p} (h : p.2 ∈ branchDomain) :
    extendedChart p = unfilledChart false true p :=
  extendedChart_unfilledChart ((branchDomain_iff (branchDomain_chartDomain h)).mp h)

lemma extendedChart_unfilledRegion (p) :
    extendedChart p ∈ BranchPoint.unfilledRegion ↔ transitionRadius < ‖p.2‖ := by
  rcases le_or_gt ‖p.2‖ transitionRadius with h | h
  · rw [extendedChart_transitionRadius h]
    exact iff_of_false (fillingChart_unfilledRegion (profile.branchedCoords_transitionRadius h))
      (not_lt.mpr h)
  rw [extendedChart_unfilledChart h]
  exact iff_of_true (unfilledChart_to false true _) h

lemma high {p} (h : ‖p.2‖ ≤ Coordinates.innerRadius) : ‖(profile.branchedCoords p).2‖ < 1 :=
  profile.branchedCoords_innerRadius (FillingChart.radius_lt (by norm_num)) h

lemma extendedChart_innerRadius {p} (h : ‖p.2‖ ≤ Coordinates.innerRadius) :
    extendedChart p = BranchPoint.fillingChart (profile.branchedCoords p) := by
  rcases le_or_gt ‖p.2‖ transitionRadius with l|l
  · exact extendedChart_transitionRadius l
  rw [extendedChart_unfilledChart l]
  obtain ⟨x, w⟩ := p
  have g := depthOfRadius_small ⟨l, h⟩
  let d : OpenUnit := ⟨depthOfRadius ‖w‖, g.1, g.2.trans_lt (by norm_num)⟩
  let z := diskCoord (profile.branchedCoords (x, w)).2
  have e : z.val = polarPoint (cuspPhase false * x)⁻¹ (FillingChart.radius d.val) := by
    rw [diskCoord_val (BranchPoint.high h)]
    simp [BranchProfile.branchedCoords, cuspPhase, d, profile.outer_profile ‖w‖ l.le]
  have k := tube_unfilledChart false x (unitDirection w) d g.2 z e
  change unfilledChart false true (x, rightCable.innerChart true false (unitDirection w)
      (depthOfRadius ‖w‖)) =
    (FillingChart.chart false).f ((1 * x)^2 / unitDirection w, z) at k
  rw [branchAngle_radius, one_mul] at k
  exact k

lemma ne {z : ℂ} (h : z ∈ Coordinates.chartDomain rightCable) : z ≠ 0 := (chartDomain_disk h).2.1

lemma extendedChart_pos (p) (h : p.2 ∈ Coordinates.chartDomain rightCable) :
    Manifold.Orientation.PreservesOrientationAt orbit branchedInterior.orientation extendedChart
      p := by
  rcases le_or_gt ‖p.2‖ transitionRadius with l|l
  · have t := l.trans_lt transitionRadius_innerRadius
    exact ((profile.branchedCoords_neg p.1 (ne h)).comp (fillingChart_pos _
          (BranchPoint.high t.le))).germ
      (by filter_upwards [continuous_snd.norm.continuousAt.eventually (eventually_lt_nhds t)]
        with q hq using (extendedChart_innerRadius hq.le).symm)
  exact (unfilledChart_pos false true p ((branchDomain_iff h).mpr l)).germ
    (by filter_upwards [continuous_snd.norm.continuousAt.eventually (eventually_gt_nhds l)]
      with q hq using (extendedChart_unfilledChart hq).symm)

lemma extendedChart_inj :
    InjOn extendedChart (Prod.snd ⁻¹' Coordinates.chartDomain rightCable) := by
  intro p h q k e
  have iff : transitionRadius < ‖p.2‖ ↔ transitionRadius < ‖q.2‖ := by rw [← extendedChart_unfilledRegion,e, extendedChart_unfilledRegion]
  rcases le_or_gt ‖p.2‖ transitionRadius with l|l
  · have m := not_lt.mp (mt iff.mpr (not_lt.mpr l))
    rw [extendedChart_transitionRadius l, extendedChart_transitionRadius m] at e
    exact profile.branchedCoords_inj (ne h) (fillingChart_inj
      ((profile.branchedCoords_transitionRadius l).trans_lt innerScale_lt) ((profile.branchedCoords_transitionRadius m).trans_lt innerScale_lt) e)
  have m := iff.mp l
  rw [extendedChart_unfilledChart l, extendedChart_unfilledChart m] at e
  exact unfilledChart_inj false true ((branchDomain_iff h).mpr l) ((branchDomain_iff k).mpr m) e

def axis (a) := BranchPoint.fillingChart (a, 0)

lemma low_axis (a : Circle) : ‖(a, (0 : ℂ)).2‖ ≤ innerScale := by simpa using innerScale_pos.le

lemma axis_cuspAngle (a) : cuspAngle false (cableInclusion false (axis a)) = a :=
  fillingChart_cuspAngle (low_axis a)

lemma axis_extendedChart (a) {p} (h : p.2 ∈ Coordinates.chartDomain rightCable) :
    axis a ≠ extendedChart p := by
  intro e
  have l :=
    not_lt.mp (mt (extendedChart_unfilledRegion p).mpr (e ▸ fillingChart_unfilledRegion
          (low_axis a)))
  rw [extendedChart_transitionRadius l] at e
  have g :=
    fillingChart_inj ((low_axis a).trans_lt innerScale_lt)
      ((profile.branchedCoords_transitionRadius l).trans_lt innerScale_lt) e
  exact profile.nz (ne h) (congrArg Prod.snd g.symm)

lemma extendedChart_onto (v : branchedInterior.X) :
    (∃ p, p.2 ∈ Coordinates.chartDomain rightCable ∧ extendedChart p = v) ∨ v ∈ range axis := by
  by_cases h : v ∈ BranchPoint.unfilledRegion
  · obtain ⟨p, hp, rfl⟩ := unfilledChart_onto false true v h
    exact .inl ⟨p, branchDomain_chartDomain hp, extendedChart_puncturedDomain hp⟩
  obtain ⟨⟨a, z⟩, l, rfl⟩ := fillingChart_onto h
  by_cases nz : z = 0
  · subst z; exact .inr ⟨a, rfl⟩
  obtain ⟨p, hp, e⟩ := profile.branchedCoords_onto a ⟨norm_pos_iff.mpr nz, l⟩
  exact .inl ⟨p, chartDomain_B ⟨hp.1, hp.2.trans transitionRadius_innerRadius.le⟩,
    (extendedChart_transitionRadius hp.2).trans (congrArg _ e)⟩

lemma extendedChart_cuspAngle (p) (l : ‖p.2‖ ≤ transitionRadius) :
    cuspAngle false (cableInclusion false (extendedChart p)) = p.1^2 / unitDirection p.2 := by
  rw [extendedChart_transitionRadius l]
  exact fillingChart_cuspAngle (profile.branchedCoords_transitionRadius l)

lemma extendedChart_turn (x z) :
    cuspAngle false (cableInclusion false (extendedChart (x, z))) =
    x^2 * cuspAngle false (cableInclusion false (extendedChart (1, z))) := by
  rcases le_or_gt ‖z‖ transitionRadius with l|l
  · rw [extendedChart_cuspAngle (x, z) l, extendedChart_cuspAngle (1, z) l]
    simp [div_eq_mul_inv]
  rw [extendedChart_unfilledChart (p := (x, z)) l, extendedChart_unfilledChart (p := (1, z)) l]
  exact unfilledChartInPage_turn x z

open scoped ComplexConjugate

def conjugateChart (p : Circle × ℂ) := BranchPoint.fillingChart (p.1, conj p.2)

lemma conjugateChart_axis (a) : conjugateChart (a, 0) = axis a :=
  congrArg (fun z => BranchPoint.fillingChart (a, z)) (map_zero _)

lemma conjugateChart_pos (p : Circle × ℂ) (h : ‖p.2‖ < 1) :
    Manifold.Orientation.PreservesOrientationAt orbit branchedInterior.orientation conjugateChart
      p := by
  have g :=
    (Manifold.Orientation.PreservesOrientation.identity Manifold.Orientation.circleOrientation).prod
      Manifold.Orientation.negative_complex_conj
  rw [Manifold.Orientation.rightFirst_neg_right] at g
  exact (g.pointwise p).comp (fillingChart_pos _ (by simpa using h))

lemma extendedChart_near : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ y,
    conjugateChart (cuspAngle false (cableInclusion false (extendedChart (y, z))),
        polarPoint y (Real.sqrt ‖z‖)) =
      extendedChart (y, z) := by
  filter_upwards [profile.sqrt_germ_near, Metric.ball_mem_nhds _ transitionRadius_pos] with z hz l y
  have lt : ‖(y, z).2‖ ≤ transitionRadius := le_of_lt (by simpa using l)
  rw [extendedChart_cuspAngle _ lt, extendedChart_transitionRadius lt, conjugateChart]
  dsimp only; rw [← hz y]; rfl

end BranchPoint
end Western.PageCharts.Coordinates

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Western.PageCharts.Coordinates
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Manifold.Surface hiding logPolar
open Set Function Filter _root_.Topology
open Decomposition Skein.FramedFamily
open scoped ContDiff
open Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts Pages.PlanarCurves
open Manifold.PlanarIsotopy hiding liftAngle
open Skein.FramedCurve
open PageFibration PageFibration.PuncturedDisk

open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing Lattice.AttachingRegions
open Decomposition.Seams hiding fiberAction
open Decomposition.Western
open Decomposition.Western hiding pantsVertex cablePiece

def pieceChart : (c b : Bool) → Circle × ℂ → (pieceInterior c b).X
  | c, false => unfilledChart c false
  | true, true => unfilledChart true true
  | false, true => BranchPoint.extendedChart

variable (c b : Bool) {s : ℝ}

def coordinateDomain : Set (Circle × ℂ) := Prod.snd ⁻¹' Coordinates.chartDomain (part c b)

lemma coordinateDomain_puncturedDomain {p} (h : p.2 ∈ puncturedDomain c b) :
    p ∈ coordinateDomain c b :=
  puncturedDomain_chartDomain c b h

lemma product_mem_puncturedDomain {p} (h : p ∈ coordinateDomain c false) :
    p.2 ∈ puncturedDomain c false := by
  cases c <;> exact h

lemma pieceChart_pos {p} (h : p ∈ coordinateDomain c b) :
    Manifold.Orientation.PreservesOrientationAt orbit (pieceInterior c b).orientation
      (pieceChart c b) p := by
  cases b
  · exact unfilledChart_pos c false p (product_mem_puncturedDomain c h)
  cases c
  · exact BranchPoint.extendedChart_pos p h
  · exact unfilledChart_pos true true p h

lemma pieceChart_inj : InjOn (pieceChart c b) (coordinateDomain c b) := by
  cases b
  · exact (unfilledChart_inj c false).mono (fun _ h => product_mem_puncturedDomain c h)
  cases c
  · exact BranchPoint.extendedChart_inj
  · exact unfilledChart_inj true true

def chartInPage := (pieceEmbedding c b).f ∘ pieceChart c b

lemma pieceChart_unfilledChart {p} (h : p.2 ∈ puncturedDomain c b) :
    pieceChart c b p = unfilledChart c b p := by
  cases b; rfl
  cases c; exact BranchPoint.extendedChart_puncturedDomain h
  rfl

lemma chartInPage_unfilledChartInPage {p} (h : p.2 ∈ puncturedDomain c b) :
    chartInPage c b p = unfilledChartInPage c b p :=
  congrArg _ (pieceChart_unfilledChart c b h)

lemma chartInPage_mem (p) : chartInPage c b p ∈ unfilledRegion c := by
  cases b; exact unfilledChartInPage_mem c false p
  cases c; exact unfilledRegion_B _
  exact unfilledChartInPage_mem true true p

lemma chartInPage_meet (a) (hs : s ∈ seamInterval) (l : (part c b).orientHeight s < 0) :
    chartInPage c b ((part c b).outerChart (a, s)) = nodeChart c (a, s) :=
  (chartInPage_unfilledChartInPage c b (nodeCoord_mem_puncturedDomain c b a hs l)).trans
    (unfilledChartInPage_meet c b a hs l)

/-- Axis at B cable. -/
def branchFiber (a) := cableInclusion false (BranchPoint.axis a)

lemma branchFiber_cuspAngle (a) : cuspAngle false (branchFiber a) = a :=
  BranchPoint.axis_cuspAngle a

/-! ## Height -/

def pieceHeight : (pieceInterior c b).X → ℝ :=
  extend ((coordinateDomain c b).domRestrict (pieceChart c b)) (fun p => (part c b).height p.val.2)
    (fun _ => heightOfRadius b 0)

lemma pieceHeight_pieceChart {p} (h : p ∈ coordinateDomain c b) :
    pieceHeight c b (pieceChart c b p) = (part c b).height p.2 :=
  (pieceChart_inj c b).injective.extend_apply (fun p => (part c b).height p.val.2) _ ⟨p, h⟩

lemma pieceHeight_lt (x) : (part c b).orientHeight (pieceHeight c b x) < 0 := by
  by_cases h : ∃ p, (coordinateDomain c b).domRestrict (pieceChart c b) p = x
  · obtain ⟨⟨p, h⟩, rfl⟩ := h
    exact (pieceHeight_pieceChart c b h).symm ▸ chartDomain_lt h
  rw [pieceHeight, extend_apply' _ _ _ h, orientHeight, part_side]
  cases b <;> norm_num [heightOfRadius]

def height : (pageInterior c).X → ℝ :=
  extend (productInclusion c) (pieceHeight c false) (extend (cableInclusion c) (pieceHeight c true)
      (fun _ => 0))

lemma height_pieceEmbedding (x) :
    Coordinates.height c ((pieceEmbedding c b).f x) = pieceHeight c b x := by
  cases b
  · exact (pieceEmbedding c false).inj.extend_apply ..
  have k : (pieceEmbedding c true).f x ∉ range (productInclusion c) :=
    by rintro ⟨u,h⟩; exact productInclusion_cableInclusion c u x h
  rw [Coordinates.height, extend_apply' _ _ _ k]
  exact (pieceEmbedding c true).inj.extend_apply ..

lemma height_chartInPage {p} (h : p ∈ coordinateDomain c b) :
    Coordinates.height c (chartInPage c b p) = (part c b).height p.2 :=
  (height_pieceEmbedding c b _).trans (pieceHeight_pieceChart c b h)

lemma height_branchFiber (a) :
    Coordinates.height false (branchFiber a) = heightOfRadius true 0 := by
  refine (height_pieceEmbedding false true (BranchPoint.axis a)).trans (extend_apply' _ _ _ ?_)
  rintro ⟨⟨p, h⟩, e⟩
  exact BranchPoint.axis_extendedChart a h e.symm

lemma height_nodeTorus (x) : Coordinates.height c (nodeTorus c x) = 0 := by
  have h : nodeTorus c x ∉ range (productInclusion c) :=
    by rintro ⟨u,h⟩; exact nodeTorus_productInclusion c x u h.symm
  have k : nodeTorus c x ∉ range (cableInclusion c) :=
    by rintro ⟨u,h⟩; exact nodeTorus_cableInclusion c x u h.symm
  rw [Coordinates.height, extend_apply' _ _ _ h, extend_apply' _ _ _ k]

lemma height_productInclusion (u) : Coordinates.height c (productInclusion c u) < 0 :=
  (height_pieceEmbedding c false u).trans_lt (pieceHeight_lt c false u)

lemma height_cableInclusion (v) : 0 < Coordinates.height c (cableInclusion c v) := by
  refine lt_of_lt_of_eq ?_ (height_pieceEmbedding c true v).symm
  simpa [orientHeight, part_side] using pieceHeight_lt c true v

lemma pieceEmbedding_or_nodeTorus {w} (l : (part c b).orientHeight (Coordinates.height c w) ≤ 0) :
    w ∈ range (pieceEmbedding c b).f ∨ w ∈ range (nodeTorus c) := by
  rw [orientHeight, part_side] at l
  rcases mem_piece_or_node c w with ⟨u,rfl⟩|⟨v,rfl⟩|h
  · cases b; exact .inl ⟨u, rfl⟩
    exact (not_lt.mpr (neg_nonpos.mp l) (height_productInclusion c u)).elim
  · cases b
    · exact (not_lt.mpr l (height_cableInclusion c v)).elim
    exact .inl ⟨v, rfl⟩
  · exact .inr h

lemma height_node (a) (hs : s ∈ seamInterval) :
    nodeChart c (a, s) ∈ unfilledRegion c ∧ Coordinates.height c (nodeChart c (a, s)) = s := by
  by_cases h : s = 0
  · rw [h, nodeChart_nodeTorus]
    exact ⟨nodeTorus_mem c _, height_nodeTorus c _⟩
  obtain ⟨b, l⟩ : ∃ b, (part c b).orientHeight s < 0 :=
    (lt_or_gt_of_ne h).elim (fun l => ⟨false, l⟩)
      (fun l => ⟨true, by simpa [orientHeight, part_side]⟩)
  rw [← chartInPage_meet c b a hs l, height_chartInPage c b (coordinateDomain_puncturedDomain c b
        (nodeCoord_mem_puncturedDomain c b a hs l))]
  exact ⟨chartInPage_mem .., h_outerChart _ _ hs⟩

def nodeCoordinates : SeamCoordinates (pageInterior c) where
  domain := unfilledRegion c
  height := Coordinates.height c
  angle := cuspAngle c
  seamChart := nodeChart c
  seamChart_mem a _ hs := (height_node c a hs).1
  seamChart_h a _ hs := (height_node c a hs).2
  seamChart_x _ _ _ := nodeChart_cuspAngle ..
  seamChart_inj _ := nodeChart_inj ..
  seamChart_pos a _ hs := nodeChart_pos c a hs

def partialOrbitChart : PartialOrbitChart (nodeCoordinates c) (part c b) where
  partialMap := chartInPage c b
  pos _ h := (pieceChart_pos c b h).comp ((pieceEmbedding c b).preservesOrientation.pointwise _)
  mem p _ := chartInPage_mem c b p
  inj := (pieceEmbedding c b).inj.comp_injOn (pieceChart_inj c b)
  preservesHeight _ h := height_chartInPage c b h
  agrees_on_node _ _ hs l := chartInPage_meet c b _ hs l

def orbitChart := (partialOrbitChart c b).orbitChart

def orbitMap := (orbitChart c b).raw

lemma orbitMap_chartInPage {p} (h : p ∈ coordinateDomain c b) :
    orbitMap c b p = chartInPage c b p :=
  (partialOrbitChart c b).extendToNode_partialMap h

lemma orbitMap_nodeTorus (x) :
    ∃ y z, z ∈ (part c b).disk ∧ orbitMap c b (y, z) = nodeTorus c x := by
  obtain ⟨a, rfl⟩ := (resetAngle_bij c).2 x
  exact ⟨_, _, (part c b).outerChart_mem a seamInterval_zero,
    ((orbitChart c b).seamChart a seamInterval_zero).trans (nodeChart_nodeTorus c a)⟩

lemma orbitMap_pieceEmbedding {p} (h : p ∈ coordinateDomain c b) :
    ∃ y z, z ∈ (part c b).disk ∧ orbitMap c b (y, z) = (pieceEmbedding c b).f (pieceChart c b p) :=
  ⟨p.1, p.2, chartDomain_disk h, orbitMap_chartInPage c b h⟩

lemma orbitMap_cuspAngle (k : part c b ≠ rightCable) {p} (h : p.2 ∈ (part c b).disk) :
    cuspAngle c (orbitMap c b p) = p.1 := by
  apply (partialOrbitChart c b).basic_cuspAngle k _ p h
  intro q _
  cases b
  · exact unfilledChartInPage_cuspAngle c false k q.1 q.2
  cases c; exact (k rfl).elim
  exact unfilledChartInPage_cuspAngle true true k q.1 q.2

def productChart : ProductChart (nodeCoordinates c) false where
  toTorusChart := orbitChart c false
  angle_eq x z hz := orbitMap_cuspAngle c false (by cases c <;> decide) (p := (x, z)) hz
  reach w _ l := by
    rcases pieceEmbedding_or_nodeTorus c false l with ⟨u,rfl⟩|⟨x,rfl⟩
    · obtain ⟨p, hp, rfl⟩ := unfilledChart_onto c false u
        ((raw_all (pieceIndex c false) (by cases c <;> decide)).2 u)
      exact orbitMap_pieceEmbedding c false (coordinateDomain_puncturedDomain c false hp)
    · exact orbitMap_nodeTorus c false x

def ordinaryCableChart : ProductChart (nodeCoordinates true) true where
  toTorusChart := orbitChart true true
  angle_eq x z hz := orbitMap_cuspAngle true true (by decide) (p := (x, z)) hz
  reach w hw l := by
    rcases pieceEmbedding_or_nodeTorus true true l with ⟨u,rfl⟩|⟨x,rfl⟩
    · obtain ⟨p, hp, rfl⟩ := unfilledChart_onto true true u ((cableInclusion_iff u).mp hw)
      exact orbitMap_pieceEmbedding true true (coordinateDomain_puncturedDomain true true hp)
    · exact orbitMap_nodeTorus true true x

lemma branchFiber_disjoint_orbitMap (a) {p} (h : p.2 ∈ rightCable.disk) :
    branchFiber a ≠ orbitMap false true p := by
  intro e
  have eq : heightOfRadius true 0 = rightCable.height p.2 :=
    (height_branchFiber a).symm.trans
      ((congrArg _ e).trans ((orbitChart false true).height_eq p.1 h))
  have hp : p ∈ coordinateDomain false true :=
    (chartDomain_iff h).mpr (eq ▸ (show -heightOfRadius true 0 < 0 by norm_num [heightOfRadius]))
  rw [orbitMap_chartInPage _ _ hp] at e
  exact BranchPoint.axis_extendedChart a hp ((pieceEmbedding false true).inj e)

def branchNeighborhood := cableInclusion false ∘ BranchPoint.conjugateChart

lemma branchNeighborhood_branchFiber (a) : branchNeighborhood (a, 0) = branchFiber a :=
  congrArg (cableInclusion false) (BranchPoint.conjugateChart_axis a)

lemma orbitMap_near : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ rightCable.disk → ∀ y,
    cuspAngle false (orbitMap false true (y, z)) = y^2 / unitDirection z ∧
    branchNeighborhood (cuspAngle false (orbitMap false true (y, z)),
        polarPoint y (Real.sqrt ‖z‖)) =
      orbitMap false true (y, z) := by
  filter_upwards [BranchPoint.extendedChart_near, Metric.ball_mem_nhds _
      transitionRadius_pos] with z e l hz y
  have s : ‖z‖ ≤ transitionRadius := le_of_lt (by simpa using l)
  have h : (y, z) ∈ coordinateDomain false true :=
    chartDomain_B ⟨norm_pos_iff.mpr hz.2.1, s.trans transitionRadius_innerRadius.le⟩
  rw [orbitMap_chartInPage _ _ h]
  exact ⟨BranchPoint.extendedChart_cuspAngle (y, z) s, congrArg (cableInclusion false) (e y)⟩

def branchedCableChart : CableChart (nodeCoordinates false) where
  toTorusChart := orbitChart false true
  x_smoothAt w _ := cuspAngle_B w
  turn y _ hz := (partialOrbitChart false true).cone_cuspAngle (fun x z _ => BranchPoint.extendedChart_turn x z) y hz
  vertical := by
    filter_upwards [orbitMap_near] with z h hz
    exact (h hz 1).1.trans (by simp)
  constant := by
    refine ⟨1, ?_⟩
    filter_upwards [unfilledChartInPage_near] with z h hz
    obtain ⟨k, e⟩ := h hz
    change cuspAngle false (orbitMap false true (1, z)) = 1
    have k' : (1, z) ∈ coordinateDomain false true := coordinateDomain_puncturedDomain _ _ k
    rw [orbitMap_chartInPage _ _ k', chartInPage_unfilledChartInPage false true (p := (1, z)) k, e]
  tube := branchNeighborhood
  axis_pos a := (BranchPoint.conjugateChart_pos (a, 0) (by simp)).comp
    ((pieceEmbedding false true).preservesOrientation.pointwise _)
  axis_mem _ := unfilledRegion_B _
  axis_h a := by rw [branchNeighborhood_branchFiber]; exact height_branchFiber a
  axis_x a := by rw [branchNeighborhood_branchFiber]; exact branchFiber_cuspAngle a
  axis_free a x z hz := by rw [branchNeighborhood_branchFiber]; exact branchFiber_disjoint_orbitMap a (p:=(x,z)) hz
  axis_near := by
    filter_upwards [orbitMap_near] with z h hz y using (h hz y).2
  reach w _ l := by
    rcases pieceEmbedding_or_nodeTorus false true l with ⟨u,rfl⟩|⟨x,rfl⟩
    · rcases BranchPoint.extendedChart_onto u with ⟨p,hp,rfl⟩|⟨a,rfl⟩
      · exact .inl (orbitMap_pieceEmbedding false true hp)
      · right
        change branchNeighborhood (cuspAngle false (branchFiber a), 0) = branchFiber a
        rw [branchFiber_cuspAngle, branchNeighborhood_branchFiber]
    · exact .inl (orbitMap_nodeTorus false true x)

def cableChart : (c : Bool) → Right (nodeCoordinates c) c
  | false => branchedCableChart.cableTube
  | true => ordinaryCableChart

def pairedCharts : PairedCharts c (nodeCoordinates c) := ⟨productChart c, cableChart c⟩

lemma pairedCharts_orbitChart : (pairedCharts c).torusChart b = orbitChart c b := by
  cases b; rfl
  cases c <;> rfl

lemma orbitMap_on_coordinateDomain {p} (h : p ∈ coordinateDomain c b) :
    ((pairedCharts c).torusChart b).raw p = (pieceEmbedding c b).f (pieceChart c b p) := by
  rw [pairedCharts_orbitChart]
  exact orbitMap_chartInPage c b h

lemma orbitMap_on_puncturedDomain {p} (h : p.2 ∈ puncturedDomain c b) :
    ((pairedCharts c).torusChart b).raw p = unfilledChartInPage c b p :=
  (orbitMap_on_coordinateDomain c b (coordinateDomain_puncturedDomain c b h)).trans
    (chartInPage_unfilledChartInPage c b h)

end Western.PageCharts.Coordinates

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Western.PageCharts.Coordinates
open Manifold.Gluing Manifold.TangentOrientation Manifold.Cutting
open Manifold.Surface hiding logPolar
open Set Function Filter _root_.Topology
open Decomposition Skein.FramedFamily
open scoped ContDiff
open Manifold.PlanarMulticurve Manifold.PlanarMulticurve.PageCharts Pages.PlanarCurves
open Skein.FramedCurve
open PageFibration PageFibration.PuncturedDisk

open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing Lattice.AttachingRegions
open Decomposition.Seams hiding fiberAction
open Decomposition.Western
open Decomposition.Western hiding pantsVertex cablePiece

variable {r : CorridorWidth} (d : OrientedTransport r) (c : Bool)

lemma transport_mem_unfilledRegion (p) : d.filledInteriorMap c p ∈ unfilledRegion c :=
  ⟨d.unfilledInteriorMap c p, rfl⟩

lemma angle_transport (p) :
    cuspAngle c (d.filledInteriorMap c p) = (cuspPhase c)⁻¹ * baseAngle c p.1.val := by
  rw [OrientedTransport.filledInteriorMap, comp_apply, angle_unfilled, d.unfilledMap_interiorCoords]

lemma transport_surjectiveOn_fiber (v : r.strip) (w) (hw : w ∈ unfilledRegion c)
    (e : cuspAngle c w = (cuspPhase c)⁻¹ * baseAngle c v.val) :
    ∃ y, d.filledInteriorMap c (v, y) = w := by
  obtain ⟨x, rfl⟩ := hw
  rw [angle_unfilled, mul_right_inj] at e
  have m : (unfilledPage c).body.inner.f x ∈ d.unfilledMap c '' ({v} ×ˢ univ) := by
    rw [d.unfilledMap_image]
    exact ⟨v, rfl, e.symm⟩
  obtain ⟨⟨v, y⟩, ⟨rfl, -⟩, h⟩ := m
  rcases middlePage.body.inner_or_boundary y with ⟨z,rfl⟩|⟨⟨i,t⟩,rfl⟩
  · exact ⟨z, congrArg (fillingInclusion c).inside
      ((unfilledPage c).body.inner.open_emb.injective ((d.unfilledMap_inside_read c (v, z)).trans h))⟩
  exact ((unfilledPage c).body.inner_not_boundary x ⟨_, ((d.unfilledMap_eq_cuff c _ _ t _ 0).mpr
    ⟨i, rfl, rfl, rfl⟩).symm.trans h⟩).elim

open Classical in
def pageCoord (z : ℂ) : (page 3).X :=
  if h : z ∈ Pages.PlanarCurves.puncturedPlane 3 then ⟨z, h⟩ else ⟨_,
      (puncturedPlane_nonempty 3).some_mem⟩

lemma pageCoord_val {z} (hz : z ∈ Pages.PlanarCurves.puncturedPlane 3) : (pageCoord z).val = z := by
  rw [pageCoord, dite_eq_left hz]

lemma pageCoord_pos {z} (hz : z ∈ Pages.PlanarCurves.puncturedPlane 3) :
    Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.complexOrientation
      (page 3).orientation pageCoord z :=
  ((positive_val 3).pointwise _).of_comp_left Subtype.val_injective
    (((Manifold.Orientation.PreservesOrientation.identity
            Manifold.Orientation.complexOrientation).pointwise _).germ
      (by filter_upwards [(open_puncturedPlane 3).mem_nhds hz] with z hz using (pageCoord_val hz).symm))

def orientParameter (t : ℝ) := if c then -t else t

lemma orientParameter_zero : orientParameter c 0 = 0 := by simp [orientParameter]

lemma orientParameter_ct : Continuous (orientParameter c) := by
  unfold orientParameter; split <;> fun_prop

lemma orientParameter_spin (t) : (cuspPhase c)⁻¹ * baseAngle c (orientParameter c t) = spin t := by
  cases c
  · change 1⁻¹ * spin t = spin t
    simp
  · change (-1)⁻¹ * spin (1/2 - -t) = spin t
    rw [sub_neg_eq_add, spin_add, Manifold.PlanarIsotopy.spin_half, inv_mul_cancel_left]

open Classical in
def cuspParameter (r : CorridorWidth) (c : Bool) (t : ℝ) : r.strip :=
  if h : orientParameter c t ∈ r.strip then ⟨_, h⟩ else r.center

lemma cuspParameter_val (r : CorridorWidth) (c : Bool) :
    Subtype.val ∘ cuspParameter r c =ᶠ[𝓝 0] orientParameter c := by
  have l : orientParameter c 0 ∈ r.strip := by rw [orientParameter_zero]; exact r.center.2
  filter_upwards [(orientParameter_ct c).continuousAt.eventually (r.strip.isOpen.mem_nhds l)]
    with t h
  change orientParameter c t ∈ r.strip at h
  rw [comp_apply, cuspParameter, dite_eq_left h]

lemma cuspParameter_zero : cuspParameter r c 0 = r.center :=
  Subtype.ext ((cuspParameter_val r c).eq_of_nhds.trans (orientParameter_zero c))

lemma cuspParameter_B (r : CorridorWidth) :
    Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.realOrientation r.orientation
      (cuspParameter r false) 0 :=
  (r.val_pos.pointwise _).of_comp_left Subtype.val_injective
    (((Manifold.Orientation.PreservesOrientation.identity
            Manifold.Orientation.realOrientation).pointwise _).germ
        (cuspParameter_val r false).symm)

lemma cuspParameter_C (r : CorridorWidth) :
    Manifold.Orientation.PreservesOrientationAt Manifold.Orientation.realOrientation
      r.orientation.neg (cuspParameter r true) 0 :=
  (r.val_pos.neg.pointwise _).of_comp_left Subtype.val_injective
    (((Manifold.Orientation.negative_real (f := fun t : ℝ => -t)
      (by fun_prop) (by simp)).pointwise _).germ (cuspParameter_val r true).symm)

def chart :=
  d.filledInteriorMap c ∘ Prod.map (cuspParameter r c) (Compression.pageChart.f ∘ pageCoord)

lemma chart_zero (z) :
    chart d c (0, z) = d.filledInteriorMap c (r.center, Compression.pageChart.f (pageCoord z)) := by
  rw [chart, comp_apply, Prod.map, cuspParameter_zero, comp_apply]

def pageChart : PageSection (nodeCoordinates c) where
  f := chart d c
  pos hp := by
    have t := d.positive c
    rw [Manifold.Orientation.leftFirst, Manifold.Orientation.withSign_yes _ (by decide)] at t
    have g := (pageCoord_pos hp).comp (Compression.pageChart.preservesOrientation.pointwise _)
    cases c
    · exact ((cuspParameter_B r).prod g).comp (t.pointwise _)
    · have u := (cuspParameter_C r).prod g
      rw [Manifold.Orientation.rightFirst_neg_left] at u
      exact u.comp (t.neg.pointwise _)
  germ _ := by
    filter_upwards [continuous_fst.continuousAt.eventually (cuspParameter_val r c)] with q e
    change cuspAngle c (d.filledInteriorMap c (cuspParameter r c q.1, _)) = _
    rw [angle_transport d]
    exact (congrArg (fun t => (cuspPhase c)⁻¹ * baseAngle c t) e).trans (orientParameter_spin c _)
  mem _ := transport_mem_unfilledRegion d c _
  inj := by
    intro p hp q hq e
    have k := Prod.mk.inj ((d.filledInteriorMap_open c).injective e)
    exact (pageCoord_val hp).symm.trans
      ((congrArg Subtype.val (Compression.pageChart.inj k.2)).trans (pageCoord_val hq))
  reach w hw e := by
    have h : cuspAngle c w = (cuspPhase c)⁻¹ * baseAngle c r.center.val :=
      e.trans (by rw [show r.center.val = orientParameter c 0 from (orientParameter_zero c).symm, orientParameter_spin, spin_zero])
    obtain ⟨y, rfl⟩ := transport_surjectiveOn_fiber d c _ w hw h
    obtain ⟨z, rfl⟩ := Compression.pageChart_surj y
    exact ⟨z.val,
        z.2, by rw [chart_zero, show pageCoord z.val = z from Subtype.ext (pageCoord_val z.2)]⟩

/-- Match of actual passed page with the atlas. -/
def compatibleCharts : SectionCharts (nodeCoordinates c) c :=
  (pairedCharts c).sectionCharts (pageChart d c)

/-- Suspension flow, `Manifold.PlanarMulticurve.PageCharts`, and monodromy. -/
def pageModel : PageSuspension c (pageInterior c) := (compatibleCharts d c).pageSuspension

/-- Slab embedding. -/
def thickening : Manifold.Collars.OrientedEmbedding (page 3).cylinder.inside (pageInterior c) :=
  (pageModel d c).emb

lemma thickening_center (x : (page 3).X) :
    (thickening d c).f (x, 0) = d.filledInteriorMap c (r.center, Compression.pageChart.f x) := by
  change (compatibleCharts d c).pageSuspension.f (x.val, 0/4) = _
  rw [zero_div, (compatibleCharts d c).pageSuspension_center x.prop]
  change chart d c (0, x.val) = _
  rw [chart_zero, show pageCoord x.val = x from Subtype.ext (pageCoord_val x.prop)]

def nodeCrossingPairs (b : ClassMultiplicity) : ℕ :=
  minIntersections 3 (pageModel d c).M.centralClass b / 2

end Western.PageCharts.Coordinates

end

end OAI.Geometry.ExoticSphere
