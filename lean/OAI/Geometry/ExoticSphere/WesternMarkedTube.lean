import Mathlib.Analysis.Complex.Isometry
import OAI.Geometry.ExoticSphere.WesternCollar

/-!
Rescaling the normal disk puts two parallel tori in the positive height band of the western collar.
Inserting their marked cylinder between the two cap classes evaluates the skein class of the
original cap pair.
-/

namespace OAI.Geometry.ExoticSphere

open scoped _root_.Topology _root_.Manifold ContDiff Function
open Set _root_.Topology TopologicalSpace Filter Function _root_.Manifold
  Manifold.PartialDiffeomorph
noncomputable section
namespace WesternCollar
open ExoticSphere Manifold.Gluing _root_.OAI.Geometry.ExoticSphere.Lattice Bars CapGluing BoundaryFraming
open Skein Skein.Isotopy CapChart Cap

namespace MarkedTube
open Manifold.Surface Lattice.CollarWidth Manifold.TorusGluing BoundaryFraming.AlternatingStrips
variable {H : BallOperations} (o : Manifold.ChartOrientation AmbientSpace CappedManifold)
  (e : Reparametrization.PreservesIdentity H)

def centralParameter : ClosedBand := ClosedBand.into 0

abbrev direction : Circle := CapChart.Edge25.angle centralParameter

abbrev torus (x : Manifold.TorusModel.Torus) : Boundary :=
  CapChart.Edge25.boundaryPoint x centralParameter

section mapping
open Lattice.AttachingRegions

private lemma misses_corridor (z : Manifold.TorusModel.Torus) :
    pieceCoord MarkedSeam.exteriorRow z centralParameter ∉ Set.range corridors.collar.map := by
  rintro ⟨⟨x, t⟩, h⟩; rw [MarkedSeam.exteriorRow_coordinates] at h
  obtain ⟨x, rfl⟩ := (PairedCylinder.boundaryDiffeo AttachingRegions.gluing).surjective x
  replace h := ((PairedCylinder.preservesCollar AttachingRegions.gluing).map_collar x t).trans h
  have ht := t.2.2
  rcases x with k|u
  · have g : (↑(ClosedBand.left t) : ℝ) = 0 :=
      congrArg (fun x : Cylinder.Space (tori Slot) => x.2.val) h
    change t.val - 1 = 0 at g; linarith
  have g : (↑(ClosedBand.right t) : ℝ) = 0 :=
    congrArg (fun x : Cylinder.Space (tori Slot) => x.2.val) h
  rw [ClosedBand.right_apply] at g; linarith

lemma collar_eq (x : Manifold.TorusModel.Torus) (t : OpenUnit) :
    MarkedSeam.collar x centralParameter (Band.neg (toHalf t)) = openCollar (torus x, t) := by
 rw [MarkedSeam.collar_neg]
 refine congrArg (inclusion ∘ westernPiece.collar.map) (?_ :
     (WestCorner.split West.attachment).swap.tile Rounding.standard.flip
     (pieceCoord MarkedSeam.exteriorRow x centralParameter, toHalf t) = (torus x, toHalf t))
 exact (WestCorner.split West.attachment).swap.tile_off Rounding.standard.flip _ _
   (misses_corridor _)

end mapping

def radius (t : OpenUnit) := Real.exp (thickness.width*t.val)

def diskPoint (t : OpenUnit) := toPlane.symm (radius t • (direction : ℂ))

lemma radialCoordinate_eq (t : OpenUnit) :
    thickness.inward (direction, Band.neg (toHalf t)) = radius t • (direction : ℂ) := by
 apply congrArg (fun v : ℝ => Real.exp (thickness.width*v) • (direction : ℂ)) (neg_neg (t.val))

lemma chart_diskPoint (x : Manifold.TorusModel.Torus) (t : OpenUnit) :
    chart (x, diskPoint t) = openCollar (torus x, t) := by
 rw [diskPoint, ← radialCoordinate_eq, chart_ring]; exact collar_eq x t

lemma mem_chart_source (x : Manifold.TorusModel.Torus) (t : OpenUnit) :
    (x, diskPoint t) ∈ chart.source := by
 refine ⟨trivial, Or.inr ?_⟩
 refine ⟨(direction, Band.neg (toHalf t)), ?_⟩
 change _ = toPlane (diskPoint t); rw [diskPoint, toPlane.apply_symm_apply, radialCoordinate_eq]

open Skein.SeparatingCut
local notation "E" => Skein.Euclidean 2
def         rotation : E ≃L[ℝ] E :=
  (toPlane.trans (_root_.rotation direction).toContinuousLinearEquiv).trans toPlane.symm

def         baseDepth : OpenUnit := ⟨19/40, by norm_num⟩

private def midpoint (t : OpenUnit) :=
  toPlane.symm (((radius t+radius baseDepth)/2 : ℝ) • (direction : ℂ))

private def scale (t : OpenUnit) := radius t-radius baseDepth

private lemma scale_pos {t : OpenUnit} (h : baseDepth < t) : 0 < scale t :=
 sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (show (baseDepth : ℝ) <
         t.val from h) thickness.positive))

private def rescale (t : OpenUnit) (x : TorusTube) : TorusTube :=
  (x.1, midpoint t+scale t • MarkedTube.rotation x.2)

private lemma rescale_baseDepth (x : TorusTube) :
    rescale baseDepth x = (x.1, diskPoint baseDepth) := by
 refine Prod.ext rfl ?_; change midpoint baseDepth+scale baseDepth • _ = _
 rw [scale, sub_self, zero_smul, add_zero, midpoint, show (radius baseDepth+radius baseDepth)/2 = radius baseDepth by ring]; rfl

private lemma continuous_rescale : Continuous (Function.uncurry rescale) := by
  unfold rescale midpoint scale Function.uncurry radius; fun_prop

def band : SeparatingCut.Band where
 lo := 0
 hi := 1/2
 lt := by norm_num
 levels x h := ⟨by linarith [h.1], by linarith [h.2]⟩

lemma base_mem_band (x : Manifold.TorusModel.Torus) :
    (chart (x, diskPoint baseDepth) : CappedManifold) ∈ height ⁻¹' Ioo band.lo band.hi := by
 rw [chart_diskPoint, mem_preimage]; erw [height_of_depth (torus x) baseDepth (1/4) (by norm_num [collarInterval]) (by norm_num [baseDepth])]; constructor <;> norm_num [band]

def LiesInBand (t : OpenUnit) : Prop :=
  ∀ x ∈ univ ×ˢ closedDisk 2, rescale t x ∈ chart.source ∧ chart (rescale t x) ∈
    (height ⁻¹' Set.Ioo band.lo band.hi)

private def chartBand := chart.source∩(chart ⁻¹' (height ⁻¹' Set.Ioo band.lo band.hi))

lemma isOpen_chartBand : IsOpen chartBand :=
  (continuousOn chart).isOpen_inter_preimage chart.open_source
    (continuous_height.isOpen_preimage _ isOpen_Ioo)

private abbrev productDisk : Set TorusTube := univ ×ˢ closedDisk 2

private lemma isCompact_productDisk : IsCompact productDisk :=
  (isCompact_univ.prod (isCompact_closedBall (0 : Skein.Euclidean 2) 1))

private lemma base_mapsTo_band :
    ({baseDepth} : Set OpenUnit) ×ˢ productDisk ⊆ (Function.uncurry rescale) ⁻¹' chartBand := by
 rintro ⟨g, x⟩ h
 obtain rfl : g = baseDepth := h.1
 change rescale baseDepth x ∈ chartBand; rw [rescale_baseDepth]; exact ⟨mem_chart_source .., base_mem_band _⟩

private lemma eventually_mapsTo {A B C : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] (f : A → B → C) {x : A} {V : Set B} {W : Set C} (v : IsCompact V)
    (w : IsOpen W) (h : Continuous (Function.uncurry f))
    (e : {x} ×ˢ V ⊆ (Function.uncurry f) ⁻¹' W) : ∀ᶠ i in 𝓝 x, ∀ t ∈ V, f i t ∈ W := by
 obtain ⟨U, D, v, _, p, q, W⟩ := generalized_tube_lemma isCompact_singleton v (w.preimage h) e
 filter_upwards [v.mem_nhds (p (mem_singleton x))] with a j; intro x k; exact W (show (a, x) ∈ U ×ˢ D from ⟨j, q k⟩)

lemma eventually_liesInBand : ∀ᶠ t in 𝓝 baseDepth, LiesInBand t :=
  eventually_mapsTo rescale isCompact_productDisk isOpen_chartBand continuous_rescale
    base_mapsTo_band

lemma exists_deeper_tube : ∃ t, baseDepth < t ∧ LiesInBand t := by
  obtain ⟨t,v,h⟩:= (Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds (t:=Set.Ioi baseDepth) eventually_liesInBand) self_mem_nhdsWithin)) -- Order sets swapped.
  exact ⟨_, h, v⟩

def outerDepth : OpenUnit := exists_deeper_tube.choose

lemma outer_liesInBand : LiesInBand outerDepth := exists_deeper_tube.choose_spec.2

lemma outer_scale_pos : 0 < scale outerDepth := scale_pos exists_deeper_tube.choose_spec.1

def depths (z : Bool) : OpenUnit := if z then MarkedTube.outerDepth else baseDepth

def         linearRescaling : E≃L[ℝ] E := (MarkedTube.rotation.trans
   (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := E) (Units.mk0 _ outer_scale_pos.ne')))

def         affineRescaling (v : E) := midpoint MarkedTube.outerDepth + linearRescaling v

private lemma affineRescaling_apply (v : E) :
    affineRescaling v = midpoint MarkedTube.outerDepth+scale
      MarkedTube.outerDepth•MarkedTube.rotation v := rfl

private lemma fderiv_affineRescaling (v) :
    fderiv ℝ affineRescaling v = linearRescaling.toContinuousLinearMap :=
  (linearRescaling.hasFDerivAt.const_add (midpoint MarkedTube.outerDepth) |>.fderiv)
local notation "𝓑" => 𝓘(ℝ,TubeModel)
private def tubeRescaling : TorusTube ≃ₘ⟮𝓑, 𝓑⟯ TorusTube where
  toFun := Prod.map id affineRescaling
  invFun z := (z.1, linearRescaling.symm (z.2-midpoint MarkedTube.outerDepth))
  left_inv x:=by simp only [affineRescaling,Prod.map,id_eq,add_sub_cancel_left,ContinuousLinearEquiv.symm_apply_apply]
  right_inv x := by
    simp only [affineRescaling, Prod.map, id_eq, ContinuousLinearEquiv.apply_symm_apply]; rw [add_sub_cancel]
  contMDiff_toFun := by
    have t :
        ContMDiff (𝓘(ℝ, TorusModel).prod (𝓡 2)) (𝓘(ℝ, TorusModel).prod (𝓡 2)) ∞
          (Prod.map (id (α := Torus)) affineRescaling) :=
      contMDiff_fst.prodMk (((contDiff_const.add linearRescaling.contDiff).contMDiff.comp
            (f := Prod.snd (α := Torus)) contMDiff_snd))
    rw [← modelWithCornersSelf_prod] at t; exact t
  contMDiff_invFun := by
    have t :
        ContMDiff (𝓘(ℝ, TorusModel).prod (𝓡 2)) (𝓘(ℝ, TorusModel).prod (𝓡 2)) ∞
          (fun z : TorusTube => (z.1, linearRescaling.symm (z.2-midpoint MarkedTube.outerDepth))) :=
      contMDiff_fst.prodMk (linearRescaling.symm.contDiff.contMDiff.comp
          (contMDiff_snd.sub contMDiff_const))
    rw [← modelWithCornersSelf_prod] at t; exact t

lemma rescale_markedPoint (i : Bool) :
    affineRescaling (parallelPoint i) = diskPoint (depths i) := by
 have h :=
   (show toPlane (parallelPoint i) = (ParallelTori.axis 0 i :
         ℝ) from (by simp [ParallelTori.coord, toPlane, Complex.orthonormalBasisOneI_repr_symm_apply]))
 have m :
     toPlane (MarkedTube.rotation (parallelPoint i)) = (ParallelTori.axis 0 i) •
       (direction : ℂ) := by
   change toPlane (toPlane.symm (_root_.rotation direction (toPlane (parallelPoint i)))) = _; rw [toPlane.apply_symm_apply, h, rotation_apply, Complex.real_smul, mul_comm]
 apply toPlane.injective; rw [affineRescaling_apply, map_add, map_smul, midpoint, diskPoint, toPlane.apply_symm_apply, toPlane.apply_symm_apply, m, smul_smul, ← add_smul]
 congr 1
 dsimp only [depths, scale, ParallelTori.axis]
 cases i <;> simp <;> ring

def tube : FramedTube CappedManifold where
 chart := tubeRescaling.toPartialDiffeomorph.trans chart
 source_contains p k := ⟨trivial, (outer_liesInBand p ⟨k.1, Metric.ball_subset_closedBall k.2⟩).1⟩

theorem betweenCuts : ParallelTori.BetweenCuts (S := cut o e) MarkedTube.tube band := by
  rintro x ⟨p, k, rfl⟩; exact (outer_liesInBand p ⟨k.1, Metric.ball_subset_closedBall (ParallelTori.lies k).2⟩).2

private lemma det_rotation : MarkedTube.rotation.toContinuousLinearMap.det = 1 := by
  change LinearMap.det _ = 1
  exact (LinearMap.det_conj (_root_.rotation direction).toLinearEquiv.toLinearMap
      toPlane.symm.toLinearEquiv).trans (_root_.det_rotation direction)

lemma         det_rescaling_pos : 0 < linearRescaling.toContinuousLinearMap.det := by
  have p :
      linearRescaling.toContinuousLinearMap.toLinearMap = scale MarkedTube.outerDepth •
        MarkedTube.rotation.toContinuousLinearMap.toLinearMap := rfl
  change 0 < LinearMap.det _; rw [p, LinearMap.det_smul]
  apply mul_pos (pow_pos outer_scale_pos _)
  change 0 < MarkedTube.rotation.toContinuousLinearMap.det; rw [det_rotation]; norm_num

def         parallelPair : ParallelTori.FramedPair chart where
  slice i := ⟨affineRescaling (parallelPoint i), (basisOn i).symm.trans linearRescaling, fun z => by rw [rescale_markedPoint]; exact mem_chart_source ..⟩
  centers_ne u := parallelPoint_sep (linearRescaling.injective (add_left_cancel u.symm))

lemma         tube_at_markedPoint (z : Torus) (i : Bool) :
    MarkedTube.tube.sliceMap (parallelPoint i) z = (parallelPair.slice i).param z := rfl

lemma chart_frame (i : Bool) (z : Torus) (v : TubeModel) :
 parallelPair.sheet.frame (MarkedTube.tube.sliceMap (parallelPoint i) z)
   (MarkedTube.tube.chart.tangent (z, (parallelPoint i).val) v) = basisOn i v.2 := by
 rw [tube_at_markedPoint]
 let f := tubeRescaling.toPartialDiffeomorph
 have hq := tangent_trans f chart (MarkedTube.tube.mem_source (parallelPoint i) z)
 change parallelPair.sheet.frame ((parallelPair.slice i).param z) ((f.trans chart).tangent
     (z, (parallelPoint i).val) v) = _
 rw [hq]; erw [parallelPair.frame_apply]
 let t := ((tubeRescaling (z, (parallelPoint i).val)).2)
 change (basisOn i) (linearRescaling.symm _) = _
 apply congrArg (basisOn i)
 change linearRescaling.symm ((mfderiv 𝓑 𝓑 tubeRescaling (z, (parallelPoint i).val) v).2) = _
 rw [ParallelTori.normal_component (g := tubeRescaling) (f := affineRescaling)
     (tubeRescaling.contMDiff.mdifferentiable (by simp) _)
     (contDiff_const.add linearRescaling.contDiff|>.contDiffAt) (EventuallyEq.rfl) _,
     fderiv_affineRescaling]
 exact linearRescaling.symm_apply_apply _

lemma         matching_orientation (i : Bool) :
    0 < (parallelPair.slice i).frame.toContinuousLinearMap.det*(basisOn
        i).toContinuousLinearMap.det := by
 let b := basisOn i
 have m :
     (parallelPair.slice i).frame.toContinuousLinearMap.det =
       linearRescaling.toContinuousLinearMap.det * b.symm.toContinuousLinearMap.det :=
   LinearMap.det_comp ..
 rw [m, mul_assoc]; erw [← LinearMap.det_comp]
 change 0 < linearRescaling.toContinuousLinearMap.det * LinearMap.det
   (b.symm.toContinuousLinearMap.toLinearMap.comp b.toContinuousLinearMap.toLinearMap)
 rw [show _ = LinearMap.id from (LinearMap.ext (fun x => b.symm_apply_apply x) : b.symm.toContinuousLinearMap.toLinearMap.comp b.toContinuousLinearMap.toLinearMap = LinearMap.id), LinearMap.det_id, mul_one]; exact det_rescaling_pos

theorem         parallel_sheet_eq :
    parallelPair.sheet = Tube.Filling.parallelPair (S := cut o e) tube := by
 let a := Tube.Filling.closedPair_framed (S := cut o e) MarkedTube.tube
 apply FramedSubmanifold.ext
 · rw [ParallelTori.FramedPair.support_eq_iUnion]
   have p :
       (Tube.Filling.parallelPair (S := cut o e) MarkedTube.tube).support=⋃ s,
         range (MarkedTube.tube.sliceMap (parallelPoint s)) := a.range
   rw [p]
   apply iUnion_congr; exact fun i => (parallelPair.slice i).support_eq_range
 intro x l; rw [ParallelTori.FramedPair.support_eq_iUnion] at l
 obtain ⟨i, l⟩ := mem_iUnion.mp l; obtain ⟨z, h⟩ := (parallelPair.slice i).support_eq_range ▸ l
 rw [show x = MarkedTube.tube.sliceMap (parallelPoint i) z from h.symm]
 apply ContinuousLinearMap.ext; intro v
 obtain ⟨v, rfl⟩ :=
   (MarkedTube.tube.chart.tangentIso (MarkedTube.tube.mem_source (parallelPoint i) z)).surjective v
 exact (chart_frame i z v).trans (a.frame ..).symm

local notation "ct" => (cut o e)
private lemma parallel_class_eq :
    parallelPair.skeinClass o H = LasagnaModule.mk (Tube.Filling.closedPair
        (S := ct) MarkedTube.tube) := by

 suffices p :
     ∀ w : FramedSubmanifold AmbientSpace CappedManifold 2, w = Tube.Filling.parallelPair
       (S := ct) MarkedTube.tube → ∀k : IsCompact w.support,
       LasagnaModule.classOf (Diagram.closedSheet o w k Diagram.vacuumLinks) (Diagram.vacuumVal H) = LasagnaModule.mk (Tube.Filling.closedPair (S := ct) MarkedTube.tube) from p _ (parallel_sheet_eq ..) parallelPair.isCompact_support
 intro w r; subst w; intro; rfl

private def normalDisk := toPlane ⁻¹' Metric.ball (0 : ℂ) thickness.outerRadius

private theorem product_subset_chart : univ×ˢnormalDisk ⊆ chart.source := by
  rintro ⟨x, v⟩ ⟨a, t⟩; refine ⟨a, ?_⟩
  by_cases h : toPlane v ∈ closedUnitDisk
  · exact disc_subset_extendedDisc h
  right
  set z := toPlane v
  have V : z ≠ 0 :=
    fun k => h (k ▸ (show (0 : ℂ) ∈ closedUnitDisk from Metric.mem_closedBall_self zero_le_one))
  obtain ⟨⟨r, w⟩, g⟩ := mem_range_logPolar z V
  have m := (norm_logPolar (r, w) : ‖logPolar (r, w)‖ = Real.exp w)
  rw [show logPolar (r, w) = z from g] at m
  have l : 1 < Real.exp w := m ▸ lt_of_not_ge (mt (mem_closedUnitDisk z).2 h)
  have L := mem_ball_zero_iff.mp (show z ∈ _ from t)
  have e := Real.exp_lt_exp.mp (show Real.exp w < Real.exp thickness.width from m ▸ L)
  let q : Manifold.Gluing.Band := ⟨w/thickness.width, (by constructor <;> first
      | (simpa using ((div_lt_iff₀ thickness.positive).2 (by simpa using e)))
      | exact lt_trans (by norm_num:(-1:ℝ)<0) (div_pos (Real.one_lt_exp_iff.mp l) thickness.positive) )⟩
  use (r, Band.reflect q); change logPolar (r, thickness.width * (- (-(w/thickness.width)))) = z
  rw [neg_neg, mul_div_cancel₀, g]; exact thickness.positive.ne'

abbrev markedFilling := Tube.Filling.closedPair (S := cut o e) MarkedTube.tube

def capFilling (t : ClosedBand) (l : Bool → Half) (p : l false ≠ l true) : Filling o H :=
 let Q := Edge25.framedPair t l p; ⟨0, Diagram.vacuumLinks, 0, Diagram.closedSheet o _ Q.isCompact_support _, Diagram.vacuumVal H⟩

lemma cap_class_eq_marked (t : ClosedBand) (l : Bool → Half) (p : l false ≠ l true) :
    LasagnaModule.mk (capFilling o (H := H) t l p) = LasagnaModule.mk (markedFilling o e) := by
 rw [← parallel_class_eq]
 change (Edge25.framedPair t l p).skeinClass o H = _
 apply Eq.symm; apply ParallelTori.skeinClass_eq_of_same_orientation o H ( (convex_ball 0 _).linear_preimage toPlane.toLinearMap) _ product_subset_chart
 · intro i; change toPlane (affineRescaling (parallelPoint i)) ∈ Metric.ball _ _
   rw [rescale_markedPoint, diskPoint, toPlane.apply_symm_apply, ← radialCoordinate_eq]; exact mem_ball_zero_iff.mpr (thickness.norm_outward_lt _)
 · intro i; apply Metric.closedBall_subset_ball (CollarWidth.one_lt_outerRadius _); exact Edge25.pushOff_mem_disc ..
 · exact matching_orientation
 exact (toPlane.continuous.tendsto 0) ((toPlane.map_zero).symm ▸ Metric.ball_mem_nhds (0 : ℂ)
     (Real.exp_pos _))

end MarkedTube
end WesternCollar

end

end OAI.Geometry.ExoticSphere

/-! Exact closed readings source, geometry part. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section
open scoped ContDiff _root_.Manifold Function _root_.Topology
namespace WesternCollar.MarkedClass
open WesternCollar
open ExoticSphere
open Manifold.Gluing CapGluing ExoticSphere
open Skein Skein.SeparatingCut
open Cap
open Skein.Isotopy CapChart
open Function _root_.Topology Set

/-- Push both components into the cap. -/
def depths (i : Bool) : Half := if i then ⟨1/8, by norm_num⟩ else ⟨1/10, by norm_num⟩

lemma depths_ne : depths false ≠ depths true := fun h => by
  have := congrArg Subtype.val h
  norm_num [depths] at this

open BoundaryFraming BoundaryFraming.AlternatingStrips Lattice.CollarWidth

variable (o : Manifold.ChartOrientation AmbientSpace CappedManifold) (H : BallOperations)

abbrev capPair : ParallelTori.FramedPair chart :=
  Edge25.framedPair MarkedTube.centralParameter depths depths_ne

abbrev capFilling : Filling o H :=
  MarkedTube.capFilling o (H := H) MarkedTube.centralParameter depths depths_ne

abbrev emptyFilling : Filling o H :=
  ⟨0, Diagram.vacuumLinks, 0, Diagram.empty o _, Diagram.vacuumVal H⟩

def emptyClass := LasagnaModule.mk (MarkedClass.emptyFilling o H)

def markedClass := LasagnaModule.mk (capFilling o H)

lemma det_secondFrame_pos : 0 < (basisOn true).toContinuousLinearMap.det :=
  ((LinearMap.det_id (M := Skein.Euclidean 2) (A := ℝ)).symm ▸ zero_lt_one :
    0 < LinearMap.det (LinearMap.id (M := Skein.Euclidean 2) (R := ℝ)))

/-- Arbitrary two distinct offsets in the Cartesian cap disk, arbitrary constant normal frames,
false-negative and true-positive (these flags are in *normal*, not tangent coordinates). -/
structure StandardFraming (D : ParallelTori.FramedPair chart) : Prop where
  centers_mem : ParallelTori.CentersIn normalDisc D
  det_first_neg : (D.slice false).frame.toContinuousLinearMap.det < 0
  det_second_pos : 0 < (D.slice true).frame.toContinuousLinearMap.det

lemma standardFraming_capPair : StandardFraming capPair :=
  ⟨fun i => Edge25.pushOff_mem_disc MarkedTube.centralParameter (depths i), basisOn_det,
      det_secondFrame_pos⟩

theorem class_eq_of_standardFraming (D : ParallelTori.FramedPair chart) (h : StandardFraming D) :
    D.skeinClass o H = markedClass o H := by
  have hj : normalDisc ∈ 𝓝 (0 : Skein.Euclidean 2) :=
    (toPlane.continuous.tendsto 0)
      ((toPlane.map_zero).symm ▸ Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one)
  exact ParallelTori.skeinClass_eq_of_same_orientation o H
    ((convex_closedBall 0 1).linear_preimage toPlane.toLinearMap)
    hj disc_subset_source D capPair h.centers_mem standardFraming_capPair.centers_mem <| by
    rintro (_|_)
    · exact mul_pos_of_neg_of_neg h.det_first_neg standardFraming_capPair.det_first_neg
    · exact mul_pos h.det_second_pos standardFraming_capPair.det_second_pos

variable {H}
variable (e : Reparametrization.PreservesIdentity H)

abbrev pair := MarkedTube.markedFilling o e

theorem markedClass_eq_pair : markedClass o H = LasagnaModule.mk (pair o e) :=
  MarkedTube.cap_class_eq_marked ..

theorem torusMark : SeparatingCut.ParallelTori (pair o e) MarkedTube.tube :=
  Tube.Filling.closedPair_framed ..

/-- Literal cylinder for reading. -/
def markedCylinder : PhasedFilling (MarkedTube.band.α (cut o e)) (MarkedTube.band.β (cut o e)) :=
  (torusMark o e).action (MarkedTube.betweenCuts o e)

lemma glue_markedCylinder : record (pair o e) =
   (((MarkedTube.band.above (cut o e)).glue (markedCylinder o e)).glue
         (MarkedTube.band.below (cut o e))).rep := (torusMark o e).eq_glued_action _

end WesternCollar.MarkedClass

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
open scoped ContDiff _root_.Manifold _root_.Topology
open Cap
open ExoticSphere
open Skein Skein.SeparatingCut
open Set Function Skein.Isotopy

namespace WesternCollar.MarkedClass

open WesternCollar
variable (o : Manifold.ChartOrientation AmbientSpace CappedManifold) {H : BallOperations}
    (e : Reparametrization.PreservesIdentity H)
    (χ : EulerShift.HasEulerShift H)

abbrev grading := Retiming.eulerGrading (S := cut o e) χ

end WesternCollar.MarkedClass

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Manifold _root_.Topology Function
open _root_.Manifold Function Set _root_.Topology Filter Manifold.PartialDiffeomorph
open Skein Skein.SeparatingCut ExoticSphere Manifold.Gluing
open CapGluing ExoticSphere
open Cap

noncomputable section
namespace WesternCollar
open MarkedClass WesternCollar

variable (i : Fin 4)

namespace CapTube
open Skein.Isotopy CapChart Skein.Isotopy.ParallelTori
open OpenPartialHomeomorph (univUnitBall)

private def compress :
    Manifold.SmoothPartialEquiv NormalPlane NormalPlane NormalPlane NormalPlane :=
  let u : Manifold.SmoothPartialEquiv ℂ ℂ ℂ ℂ := {
    __ := univUnitBall
    contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.contMDiffOn
    contMDiffOn_invFun := OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contMDiffOn }
  (ofLinearEquiv toPlane).trans (u.trans (ofLinearEquiv toPlane.symm))

lemma mem_compress_source (x : NormalPlane) : x ∈ CapTube.compress.source :=
  ⟨trivial, trivial, trivial⟩

def disk := toPlane ⁻¹' Manifold.Surface.closedUnitDisk

lemma compress_mem_disk (x : NormalPlane) : CapTube.compress x ∈ disk := by
 change toPlane (toPlane.symm (univUnitBall _)) ∈ Manifold.Surface.closedUnitDisk
 rw [toPlane.apply_symm_apply]
 exact Metric.ball_subset_closedBall (univUnitBall.map_source (mem_univ _))

private lemma tubeChart_eq (z : Torus) (y : NormalPlane) :
    tube.chart (z, y) = chart (z, CapTube.compress y) :=
    (chart_eq_tube ..).symm

private def compressedPair : FramedPair chart where
 slice i := ⟨CapTube.compress (parallelPoint i),
   (basisOn i).symm.trans (CapTube.compress.tangentIso (mem_compress_source (parallelPoint i))),
   fun _ => disc_subset_source ⟨mem_univ _, compress_mem_disk (parallelPoint i)⟩⟩
 centers_ne h := parallelPoint_sep (CapTube.compress.injOn_source (mem_compress_source _) (mem_compress_source _) h).symm

variable (o : Manifold.ChartOrientation AmbientSpace CappedManifold) {H : BallOperations}
  (e : Reparametrization.PreservesIdentity H)

abbrev framedTube : FramedTube (cut o e).X := tube
local notation "T" => framedTube o e

local notation "It" => 𝓘(ℝ,TorusModel)
local notation "Iu" => 𝓘(ℝ,TubeModel)
local notation "Ie" => 𝓘(ℝ, NormalPlane)
lemma contMDiff_compress : ContMDiff 𝓘(ℝ, NormalPlane) 𝓘(ℝ, NormalPlane) ∞ compress :=
  fun x => CapTube.compress.contMDiffAt (mem_compress_source x)

lemma frame_compressedPair (i z v) :
  compressedPair.sheet.frame (tube.sliceMap (parallelPoint i) z)
    (tube.chart.tangent (z, (parallelPoint i).val) v) =
  basisOn i v.2 := by
  let x := (z, (parallelPoint i).val)
  let f : TorusTube→TorusTube := Prod.map id CapTube.compress
  have b : MDifferentiableAt Iu Iu f x := by
    have k : ContMDiff ((It).prod Ie) ((It).prod Ie) ∞ f :=
       contMDiff_fst.prodMk (contMDiff_compress.comp contMDiff_snd)
    rw [← modelWithCornersSelf_prod] at k; exact k.mdifferentiable (by simp) _
  have d : (tube.chart : TorusTube→CappedManifold) = chart ∘ f := funext fun x => tubeChart_eq ..
  have j : x.1 = z := rfl
  have p : f x ∈ chart.source := (compressedPair.slice i).mem_source z
  change compressedPair.sheet.frame (tube.chart x) (mfderiv Iu (𝓡 4) _ x v) = _
  rw[d, mfderiv_comp x (chart.mdifferentiableAt (by simp) p) b]
  change compressedPair.sheet.frame ((compressedPair.slice i).param z)
    (chart.tangent (z, (compressedPair.slice i).center) ((mfderiv Iu Iu f x) v)) = _
  erw [compressedPair.frame_apply, normal_component (f := CapTube.compress) b
    (contMDiffAt_iff_contDiffAt.mp (contMDiff_compress x.2)) (Filter.EventuallyEq.rfl) v]
  rw [ContinuousLinearEquiv.symm_apply_eq, ← mfderiv_eq_fderiv]
  exact congrArg (CapTube.compress.tangent _)
    ((basisOn i).symm_apply_apply _).symm

lemma compressedPair_eq_markedTori : compressedPair.sheet = Tube.Filling.parallelPair T := by
  let a := Tube.Filling.closedPair_framed T
  apply FramedSubmanifold.ext
  · have r :
        (Tube.Filling.parallelPair T).support=⋃i, range (tube.sliceMap (parallelPoint i)) := a.range
    erw[r]
    rw [compressedPair.support_eq_iUnion]
    apply iUnion_congr
    intro i
    rw [FramedSlice.support_eq_range]
    exact congrArg range (funext fun z => (tubeChart_eq z (parallelPoint i)).symm)
  intro x l
  rw [compressedPair.support_eq_iUnion] at l
  obtain ⟨i, l⟩ := mem_iUnion.mp l
  rw[(compressedPair.slice i).support_eq_range] at l
  obtain ⟨z, h⟩ := l
  rw[show x = tube.sliceMap (parallelPoint i) z from h.symm.trans (tubeChart_eq ..).symm]
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨v, rfl⟩ := (tube.chart.tangentIso (tube.mem_source (parallelPoint i) z)).surjective v
  rw [tangentIso_apply, frame_compressedPair]; exact (a.frame ..).symm

lemma det_compress_pos (x : NormalPlane) : 0 < (CapTube.compress.tangent x).det := by
  let f := fun x : NormalPlane => ((Real.sqrt (1+‖toPlane x‖^2))⁻¹ : ℝ)
  have ff : (CapTube.compress : NormalPlane→NormalPlane) = (fun x => f x•id x) := by
    funext x
    change toPlane.symm (univUnitBall (toPlane x)) = _
    rw [OpenPartialHomeomorph.univUnitBall_apply, map_smul, toPlane.symm_apply_apply]
    rfl
  have j : ContDiff ℝ ∞ f :=
    ((((contDiff_const (c := (1 : ℝ))).add ((contDiff_norm_sq ℝ).comp toPlane.contDiff)).sqrt
   (by intro x; simp only [comp_apply];positivity)).inv
   (by intro x; simp only [comp_apply];positivity))
  have p : CapTube.compress.tangent 0 = ContinuousLinearMap.id ℝ NormalPlane := by
    rw [tangent, mfderiv_eq_fderiv, ff, fderiv_fun_smul (j.differentiable (by simp) _)
        differentiableAt_id]
    ext1
    simp [f, fderiv_id]
  have h : Continuous (fun x => (CapTube.compress.tangent x).det) := by
    have k : Continuous CapTube.compress.tangent := by
      have a := contMDiff_iff_contDiff.mp contMDiff_compress
      exact (show CapTube.compress.tangent = fderiv ℝ CapTube.compress from funext
          fun x => mfderiv_eq_fderiv).symm ▸
         a.continuous_fderiv (by simp)
    exact ContinuousLinearMap.continuous_det.comp k
  by_contra! q
  have r : 0 ≤ (CapTube.compress.tangent 0).det := by
    rw[p]
    change 0 ≤ LinearMap.det (1 : Module.End ℝ NormalPlane)
    simp
  obtain ⟨y, _, b⟩ :=
    isPreconnected_univ.intermediate_value (mem_univ x) (mem_univ 0) h.continuousOn ⟨q, r⟩
  exact (CapTube.compress.tangentIso (mem_compress_source y)).toLinearEquiv.det.ne_zero
    ((LinearEquiv.coe_det _).trans b)

private lemma det_compressedPair :
    (compressedPair.slice false).frame.toContinuousLinearMap.det < 0 ∧ 0 <
      (compressedPair.slice true).frame.toContinuousLinearMap.det := by
  have d(i) : (compressedPair.slice i).frame.toContinuousLinearMap.det =
    (CapTube.compress.tangent (parallelPoint i)).det*((basisOn i).toContinuousLinearMap.det)⁻¹ := by
    have j :
        (basisOn i).symm.toContinuousLinearMap.det = ((basisOn i).toContinuousLinearMap.det)⁻¹ :=
       by let f:=(basisOn i).toLinearEquiv; change LinearMap.det (f.symm:NormalPlane→ₗ[ℝ]NormalPlane)=(LinearMap.det (f:NormalPlane→ₗ[ℝ]NormalPlane))⁻¹; rw[←LinearEquiv.coe_det f,←LinearEquiv.coe_det f.symm, LinearEquiv.det_symm,map_inv,Units.val_inv_eq_inv_val]
    rw[← j]
    exact LinearMap.det_comp _ _
  have b : (basisOn true).toContinuousLinearMap.det = 1 :=
    LinearMap.det_id (M := NormalPlane) (A := ℝ)
  rw[d, d, b, inv_one, mul_one]
  exact ⟨mul_neg_of_pos_of_neg (det_compress_pos _) (inv_lt_zero.mpr basisOn_det),
      det_compress_pos _⟩

lemma class_eq_markedClass : LasagnaModule.mk (Tube.Filling.closedPair T) = markedClass o H := calc
  _ = compressedPair.skeinClass o H := (by
    suffices g :
        ∀w : FramedSubmanifold AmbientSpace CappedManifold 2, w = Tube.Filling.parallelPair T →
          ∀k : IsCompact w.support,
       LasagnaModule.classOf (Diagram.closedSheet o w k Diagram.vacuumLinks) (Diagram.vacuumVal H) = LasagnaModule.mk (Tube.Filling.closedPair T) from
        (g _ (compressedPair_eq_markedTori o e) compressedPair.isCompact_support).symm
    intro w r;subst w; intro; rfl)
  _ = _ := class_eq_of_standardFraming _ _ _ ⟨fun _ => compress_mem_disk _, det_compressedPair.1, det_compressedPair.2⟩

end CapTube

end WesternCollar

end

end OAI.Geometry.ExoticSphere

/-! The first arrow. -/

namespace OAI.Geometry.ExoticSphere.WesternCollar

noncomputable section
open ExoticSphere OAI.Algebra.BigradedComplex
open Skein Skein.SeparatingCut OAI.CategoryTheory.BigradedDG
open WesternCollar
open scoped Cap

namespace Evaluation
variable {M : BarData}
section band
variable {S : Ambient} (η : BarComparison S M) (J : Band)

abbrev pointedPairing : PointedPairing := ⟨M, η.targetObject J⟩

def upperClass : (pointedPairing η J).rightCohomology := η.mapUpper _ (J.above S).cls

def lowerClass : (pointedPairing η J).leftCohomology := η.mapLower _ (J.fromBottom S).cls

def actOnUpper (t : (pointedPairing η J).endCohomology) : (pointedPairing η J).rightCohomology :=
  (pointedPairing η J).rightAction.e (upperClass η J) t

variable {t : η.EndCohomology J} {a : PhasedFilling (J.α S) (J.β S)}

theorem upperClass_glue (h : η.FactorsThroughInsertion J t a) :
    η.mapUpper _ ((J.above S).glue a).cls =
      (M.R.act _ _).H.e (actOnUpper η J t) (η.cylinderClass J (J.betweenVacuum S)) := by
  rw [← gluePhased_cls, η.right_natural]
  change _ = (M.R.act (η.sourceObject J) (η.targetObject J)).H.e _ (η.cylinderClass J _)
  show (M.R.act (η.sourceObject J) (η.targetObject J)).H.e _ (η.cylinderClass J a) = _
  rw [show η.cylinderClass J a = _ from h, M.R.H_assoc]
  rfl

theorem lowerClass_stretch :
    (M.L.act _ _).H.e (η.cylinderClass J (J.betweenVacuum S)) (η.mapLower _ (J.below S).cls)
      = lowerClass η J :=
  η.push_insertionData J 0

theorem pairing_glue (h : η.FactorsThroughInsertion J t a) :
    (M.paired _).e (η.mapUpper _ ((J.above S).glue a).cls) (η.mapLower _ (J.below S).cls)
      = (pointedPairing η J).pairing.e (actOnUpper η J t) (lowerClass η J) := by
  rw [upperClass_glue η J h, M.balance, lowerClass_stretch]

end band

variable {o : Manifold.ChartOrientation AmbientSpace CappedManifold} {H : BallOperations}
  {e : Reparametrization.PreservesIdentity H}
    (χ : EulerShift.HasEulerShift H)
variable (η : BarComparison (cut o e) M)

def RepresentsMarkedCylinder (s : η.EndCohomology MarkedTube.band) : Prop :=
  ∃ a, a.rep = (MarkedClass.markedCylinder o e).rep ∧ η.FactorsThroughInsertion MarkedTube.band s a

abbrev compare := η.compare (uses_sphere o e)

/-- Empty -- including the actual lift/cut formula. -/
theorem compare_empty :
    compare η (MarkedClass.emptyClass o H) =
      (pointedPairing η MarkedTube.band).pairing.e (upperClass η MarkedTube.band)
        (lowerClass η MarkedTube.band) :=
  η.compare_vacuum _ _ 0

/-- Mark -- including the actual lift/cut formula. -/
theorem compare_marked {s} (h : RepresentsMarkedCylinder η s) :
    compare η (MarkedClass.markedClass o H) =
      (pointedPairing η MarkedTube.band).pairing.e (actOnUpper η MarkedTube.band s)
        (lowerClass η MarkedTube.band) := by
  obtain ⟨a, r, w⟩ := h
  have u : record (MarkedClass.pair o e) =
      (((MarkedTube.band.above (cut o e)).glue a).glue (MarkedTube.band.below (cut o e))).rep := by
    rw [MarkedClass.glue_markedCylinder o e]
    simp only [PhasedFilling.glue_rep, r]
  rw [MarkedClass.markedClass_eq_pair o e]
  exact (η.compare_glue _ _ _ _ u).trans (pairing_glue _ _ w)

end Evaluation
end

end OAI.Geometry.ExoticSphere.WesternCollar

namespace OAI.Geometry.ExoticSphere

open scoped _root_.Manifold _root_.Topology ContDiff Function
open Skein Skein.SeparatingCut OAI.CategoryTheory.BigradedDG OAI.Algebra.BigradedComplex
open ParallelCore Skein.Retiming
open Cap
open WesternCollar
open WesternCollar.Orientation(induced)
open Function Set Manifold.PartialDiffeomorph
noncomputable section

namespace WesternCollar.Skein

variable (F : Khovanov.DiagramChoice) (G : F.BallOperations)

abbrev cut : Ambient := WesternCollar.cut induced (F.preservesIdentity G)

end WesternCollar.Skein

end

end OAI.Geometry.ExoticSphere
