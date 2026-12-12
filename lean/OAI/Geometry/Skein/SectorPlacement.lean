import OAI.Geometry.Skein.BallPattern

/-!
An adapted chart relates the moved parallel cores to the annuli and disk pairs of the local ball
model.
-/

namespace OAI.Geometry.Skein

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold _root_.Topology
  TopologicalSpace
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix DirectSum
open Skein SeparatingCut SeparatingCut.Straightening EulerShift
noncomputable section

namespace SectorPlacement
open NormalFraming Real Complex Metric OAI.Topology.AlexanderSpanier TubePlacement TubeSlices
  TubeSlices.DiskCenters RimStraightening SectorModel SectorModel.DiskPairs
open RadialCoordinates SeparatingCut.FrameField CoreLoop SectorModel.TorusFilling DiskReading
  BallSplitting
open scoped NormalFraming.PolarTube
open ExoticSphere.ParallelCore Sector Sector.Region Sector.Meridian Sector.Meridian.Arc
  Sector.Meridian.Transport Sector.Meridian.Transport.Bidegree
open scoped Sector.Meridian Sector.Meridian.Arc
open BallPattern SectorModel.SectorChart SectorModel.ProductSurface SectorModel.Tangle
open SectorGluing
local notation "U"=> _root_.OAI.Geometry.Skein.Sector.Meridian.Arc
local notation "Π"=> NormalFraming.PolarTube.Tube
variable {S : SeparatingCut.Ambient}
local notation "R" => Tube.tubeRadius

variable (T : FramedTube S.X)

abbrev sectorRadius : ℝ := radius

lemma sectorRadius_lt_one : sectorRadius < 1 := by norm_num [sectorRadius, radius]

structure Subinterval (A : U) (t r : ℝ) : Prop where
   radius_pos : 0 < r
   interval_subset : Icc (t-r*2) (t+r*2) ⊆ A.interiorInterval

variable {u : U} {t r : ℝ}
namespace Subinterval
variable (H : Subinterval u t r)

abbrev chart := Rotation.chart t H.radius_pos T u
local notation "C"=> Subinterval.chart T H

abbrev chartImage (K : Set SectorModel.Ambient) : Set S.X := C '' Rotation.cylinder K

abbrev innerInterval := ComplementaryArc.interval t r (1/10)

abbrev coreBand := ComplementaryArc.band T u R t r (1/10)
local notation "ν"=>coreBand T (u:=u) (t:=t) (r:=r)
include H
lemma innerInterval_subset : innerInterval (t := t) (r := r) ⊆ u.interiorInterval := by
  apply Subset.trans _ H.interval_subset; apply Icc_subset_Icc <;> nlinarith [H.radius_pos]

lemma chartImage_coreBox : chartImage T H coreBox = ν := by
 let S' := u.path T
 ext x; constructor
 · rintro ⟨x, h, rfl⟩; refine ⟨Rotation.rescale t r x, ⟨?_, ?_⟩, rfl⟩
   · change _ ≤ t+r*x.2.1 ∧ t+r*x.2.1 ≤ _; have y := h.2.1; constructor <;> nlinarith only [H.radius_pos, y.1, y.2]
   change (TubePlacement.complexCoords.symm _) ∈ closedBall 0 R; rw [mem_closedBall_zero_iff, ← TubePlacement.norm_complexCoords, TubePlacement.complexCoords.apply_symm_apply]; exact mem_closedBall_zero_iff.mp h.2.2
 rintro ⟨⟨v, x, p⟩, ⟨m, h⟩, rfl⟩
 let X:Π := (x, (v-t)/r, TubePlacement.complexCoords p); have n : TubePlacement.complexCoords.symm (TubePlacement.complexCoords p) = p := TubePlacement.complexCoords.symm_apply_apply p
 have T : Rotation.rescale t r X = (v, x, p) := Prod.ext (by change t+r*((v-t)/r) = v; field_simp [H.radius_pos.ne']; ring) (Prod.ext rfl n)
 refine ⟨X, ⟨trivial, ?_, ?_⟩, (congrArg S' T)⟩
 · change -(1/10 : ℝ) ≤ _/r ∧ _/r ≤ 1/10; rw [le_div_iff₀ H.radius_pos, div_le_iff₀ H.radius_pos]; constructor <;> linarith only [m.1, m.2]
 change TubePlacement.complexCoords p ∈ Metric.closedBall 0 _; rw [mem_closedBall_zero_iff, TubePlacement.norm_complexCoords]; exact (mem_closedBall_zero_iff.mp (show p ∈ closedBall 0 R from h))

omit H
lemma half_le_sectorRadius : (1 : ℝ) / 2 ≤ sectorRadius := by norm_num [sectorRadius, radius]

end Subinterval
end SectorPlacement

end

end OAI.Geometry.Skein

namespace OAI.Geometry.Skein

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold _root_.Topology
  TopologicalSpace
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix DirectSum
open Skein SeparatingCut SeparatingCut.Straightening EulerShift
noncomputable section

namespace SectorPlacement
open NormalFraming Real Complex Metric OAI.Topology.AlexanderSpanier TubePlacement TubeSlices
  TubeSlices.DiskCenters RimStraightening SectorModel SectorModel.DiskPairs
open RadialCoordinates SeparatingCut.FrameField CoreLoop SectorModel.TorusFilling DiskReading
  BallSplitting
open scoped NormalFraming.PolarTube
open ExoticSphere.ParallelCore Sector Sector.Region Sector.Meridian Sector.Meridian.Arc
  Sector.Meridian.Transport Sector.Meridian.Transport.Bidegree
open scoped Sector.Meridian Sector.Meridian.Arc
open BallPattern SectorModel.SectorChart SectorModel.ProductSurface SectorModel.Tangle
open SectorGluing
local notation "U"=> _root_.OAI.Geometry.Skein.Sector.Meridian.Arc

variable {S : SeparatingCut.Ambient}
local notation "R" => Tube.tubeRadius
local notation "w"=> Tube.tubeRadius_lt_one
local notation "E" => Tube.outerRadius_lt_tubeRadius
variable {T : FramedTube S.X} {t r : ℝ} {u : U}
open CoreLoop.ClosedEvaluation
local notation "γ"=> PhasedBoundaryLink.cores E

abbrev ComplementFilling (T : FramedTube S.X) (A : U) := SectorFilling T w γ A.complement

namespace ComplementaryArc

variable (H : Subinterval u.complement t r)

abbrev coreBand (T : FramedTube S.X) (u : U) (t r : ℝ) :=
  Subinterval.coreBand (u := u.complement) (t := t) (r := r) T

end ComplementaryArc
end SectorPlacement

end

end OAI.Geometry.Skein

namespace OAI.Geometry.Skein

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold _root_.Topology
  TopologicalSpace
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix DirectSum
open Skein SeparatingCut SeparatingCut.Straightening EulerShift
noncomputable section

namespace SectorPlacement
open NormalFraming Real Complex Metric OAI.Topology.AlexanderSpanier TubePlacement TubeSlices
  TubeSlices.DiskCenters RimStraightening SectorModel SectorModel.DiskPairs
open RadialCoordinates SeparatingCut.FrameField CoreLoop SectorModel.TorusFilling DiskReading
  BallSplitting
open CircleCoordinates.ComplexCoordinates
open scoped NormalFraming.PolarTube
open ExoticSphere.ParallelCore Sector Sector.Region Sector.Meridian Sector.Meridian.Arc
  Sector.Meridian.Transport Sector.Meridian.Transport.Bidegree
open scoped Sector.Meridian Sector.Meridian.Arc
open BallPattern SectorModel.SectorChart SectorModel.ProductSurface SectorModel.Tangle
open SectorGluing
local notation "U"=> _root_.OAI.Geometry.Skein.Sector.Meridian.Arc

variable {S : SeparatingCut.Ambient}
local notation "R" => Tube.tubeRadius
local notation "w"=> Tube.tubeRadius_lt_one
local notation "E" => Tube.outerRadius_lt_tubeRadius
variable {T : FramedTube S.X} {t r : ℝ} {u : U}
open CoreLoop.ClosedEvaluation
local notation "γ"=> PhasedBoundaryLink.cores E

namespace PairMotion
open TubePlacement.ParallelTori TubePlacement.AdaptedCharts TubeSlices.ChartRadius
  BallPattern.Conormal

private lemma frame_at_core (z : Skein.Torus) (p : TubeModel) (i : Bool) :
    ((γ).torusSheet T).frame (T.sliceMap (parallelPoint i) z)
      (T.chart.tangent (z, (parallelPoint i).val) p) = basisOn i p.2 := by
 rw [PhasedBoundaryLink.torusSheet_cores T E (Tube.Filling.closedPair_framed T)]; exact (Tube.Filling.closedPair_framed T).frame i z p

variable {a : ℂ}

def affineCoord (a : ℂ) (r : ℝ) (x : TorusTube) : ℂ := a+r • TubePlacement.complexCoords x.2

private lemma mfderiv_affineCoord (X : TorusTube) (x : TubeModel) :
    mfderiv 𝓘(ℝ, TubeModel) 𝓘(ℝ, ℂ) (affineCoord a r) X x = r • TubePlacement.complexCoords
      x.2 := by
 let f := r • TubePlacement.complexCoords.toContinuousLinearMap; let g(x : Euclidean 2) := f x+a
 rw [show affineCoord a r = g ∘ Prod.snd from funext fun z => by apply add_comm]
 let v:= (f.hasFDerivAt (x:=X.2)).add_const a; rw [modelWithCornersSelf_prod («E»:=TorusModel) (F:=Euclidean 2)]; erw [mfderiv_comp X (show MDifferentiableAt 𝓘(ℝ,Euclidean 2) 𝓘(ℝ,ℂ) g _ from v.differentiableAt.mdifferentiableAt) mdifferentiableAt_snd,mfderiv_eq_fderiv]
 erw [v.fderiv, mfderiv_snd]; rfl

variable (H : FiberMotion T a r sectorRadius)

include H
private lemma exists_core_preimage (i : Bool) {p : S.X} (h : p ∈ levelTorus T (levelValue a r i)) :
    ∃ x : Skein.Torus, p = H.move.f (T.sliceMap (parallelPoint i) x) := by
 obtain ⟨x, u, rfl⟩ := T.chart.toPartialEquiv.surjOn h.1; refine ⟨x.1, ?_⟩; rw [H.map_core Subinterval.half_le_sectorRadius]; exact congrArg T.chart (Prod.ext rfl (TubePlacement.complexCoords.injective (((ParallelTori.mem_levelTorus T x u _).1 h).symm.trans (TubePlacement.complexCoords.apply_symm_apply _).symm)))

variable (u)

lemma frame_movedPair (i:Bool)(v:0<r) (x:S.X)(h:x∈ levelTorus T (levelValue a r i)) : (H.movedPair («U»:=u) R w E).frame x=r⁻¹ • (orientedNormal i).toContinuousLinearMap.comp (mfderiv (𝓡 4) 𝓘(ℝ,ℂ) (normalCoord T) x) := by
 obtain ⟨z, rfl⟩ := exists_core_preimage H _ h
 let X : TorusTube := (z, (parallelPoint i).val); let A := T.chart.trans H.move.chart; let x := A X; have p : X ∈ A.source := ⟨T.mem_source .., trivial⟩
 let B:= (PhasedBoundaryLink.cores E).torusSheet T; let S₁:= H.movedPair («U»:=u) R w E; have b: S₁.sheet=B.pushforward H.move.chart:= by unfold S₁ FiberMotion.movedPair; rw [show ((pairedFilling T u R w E).push _ _).sheet=_ from (rfl : _= ((pairedFilling T u R w E).sheet.pushforward H.move.chart))]; exact congrArg (fun v=> FramedSubmanifold.pushforward v H.move.chart) (ParallelTori.sheet_pairedFilling T u R w E)
 change S₁.sheet.frame x = _ • _
 apply ContinuousLinearMap.ext; intro y; obtain ⟨y, rfl⟩ := (A.tangentIso p).surjective y
 have W : normalCoord T ∘ A=ᶠ[𝓝 X] affineCoord a r := by
   let F':= affineFiber a r; have c:Continuous F':=by unfold F' affineFiber; fun_prop
   filter_upwards [H.chart_germ X (FiberMotion.core_mem_disk i Subinterval.half_le_sectorRadius z), c.continuousAt.eventually (T.chart.open_source.mem_nhds (show F' X ∈ T.chart.source from H.mem_source X (FiberMotion.core_mem_disk i Subinterval.half_le_sectorRadius z)))] with y j i; change normalCoord T (H.move.f (T.chart y)) = _; rw [show H.move.f (T.chart y) = T.chart (F' y) from j, ParallelTori.normalCoord_chart T (p := i)]; exact (map_add TubePlacement.complexCoords ..).trans (by rw [TubePlacement.complexCoords.apply_symm_apply, map_smul]; rfl)
 let η := mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (normalCoord T) x; have t : η (A.tangent X y) = r • TubePlacement.complexCoords y.2 := by
    have k := W.mfderiv_eq (I := 𝓘(ℝ, TubeModel)) (I' := 𝓘(ℝ, ℂ)); rw [mfderiv_comp X (ParallelTori.smoothAt_normalCoord T h.1|>.mdifferentiableAt (by simp)) (A.mdifferentiableAt (by simp) p)] at k
    exact (DFunLike.congr_fun k y).trans (mfderiv_affineCoord X y)
 have z' : S₁.sheet.frame x (A.tangent X y) = basisOn i y.2 := by
    rw [b]; unfold x A; rw [trans_apply, tangent_trans T.chart H.move.chart p]; exact (B.pushforward_frame_apply H.move.chart trivial (T.chart.tangent _ y)).trans (frame_at_core z y i)
 refine z'.trans ?_; change basisOn i y.2 = r⁻¹ • orientedNormal i (η (A.tangent X y)); rw [t, map_smul, inv_smul_smul₀ v.ne']; exact congrArg (basisOn i) (TubePlacement.complexCoords.symm_apply_apply _).symm
omit H
variable {u}

variable {X : AdaptedCharts.AdaptedAt S (A := (fullSlice S).piece) (u.complement.path T) t}
  {ε : ℝ} (P : ScaledChart X (ParallelTori.definingMap X) ε Tangle.width r a 2)
    (W : SectorChart.RadialBounds ε r a)
local notation "S'"=> RimStraightening.pullback P.adaptedChart (H.movedPair («U»:=u) R w E)
local notation "k'"=> P.layout
abbrev ScaledLayout := Conormal.ScaledLayout (k') 2
include H P
set_option maxHeartbeats 450000 in
lemma exists_prescribedFrame : ∃ A : PairMotion.ScaledLayout P, PrescribedFrame (k') A S' := by
 let o := (k')

 have t : normalScale ε Tangle.width o.offset r = normalScale ε Tangle.width a r :=
   congrArg (fun v => normalScale ε Tangle.width v r) P.offset_eq
 let A : TubeSlices.ScaledLayout o (normalScale ε Tangle.width o.offset r) 2 :=
   cast (congrArg (fun u => TubeSlices.ScaledLayout o u 2) t.symm) P.scaledLayout
 use A; have b : A.pulledMap = P.scaledLayout.pulledMap := by
    -- Compare angled through width w generic.
    have q(k l:ℝ) (e:k=l) (p:TubeSlices.ScaledLayout o k 2): ScaledLayout.pulledMap (cast (congrArg (fun u=> TubeSlices.ScaledLayout o u 2) e) p)=p.pulledMap:= by cases e;rfl
    exact q _ _ t.symm _
 constructor
 · exact le_rfl
 · intro x; rw [b, RimStraightening.pullback, FramedSubmanifold.mem_pushforward _ P.adaptedChart.chart.symm (show toFour x ∈ P.adaptedChart.chart.source from P.adaptedChart.source_eq.symm ▸ mem_univ _), symm_symm, P.adaptedChart_apply, H.support_movedPair u R w E Subinterval.half_le_sectorRadius, mem_iUnion]
   refine exists_congr fun i => ?_; rw [show (k').level i = levelValue a r i from congrArg (fun a => levelValue a r i) P.offset_eq]; rfl
 intro x i h; rw [b] at h ⊢
 let S₀:= H.movedPair («U»:=u) R w E; let L:=P.scaledLayout.pulledMap; let U0:=P.adaptedChart; let p:= U0.chart (toFour x); let M:=fderiv ℝ L.toFun x
 have δ :
     S₀.sheet.frame p = r⁻¹ • (orientedNormal i).toContinuousLinearMap.comp
       (mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (normalCoord T) p) := by
    apply frame_movedPair u H i P.layout.radii.radius_pos; rw [show p = X.embedding (P.scaledLayout.chart x) from P.adaptedChart_apply _]; rw [show (k').level i = levelValue a r i from congrArg (fun a => levelValue a r i) P.offset_eq] at h; exact h
 have j : toFour x ∈ U0.chart.source := U0.source_eq.symm ▸ mem_univ _
 have i' (x : ComplexPlanePair) : L.toFun x = normalCoord T (U0.chart (toFour x)) :=
   congrArg (normalCoord T) (P.adaptedChart_apply x).symm
 have w': p∈ T.chart.target:= by rw [show p=X.embedding (P.scaledLayout.chart x) from P.adaptedChart_apply _]; exact h.1
 let v :
     MDifferentiableAt 𝓘(ℝ, ComplexPlanePair) (𝓡 4) ((U0.chart : AmbientSpace→S.X) ∘ toFour) x :=
   (U0.chart.mdifferentiableAt (by simp) j).comp x toFour.differentiableAt.mdifferentiableAt
 let α := mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (normalCoord T) p
 have K :=
   mfderiv_comp x (show MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (normalCoord T)
       p from (ParallelTori.smoothAt_normalCoord T w' |>.mdifferentiableAt (by simp))) v
 rw [show (normalCoord T ∘ (U0.chart ∘ toFour)) = _ from (funext i').symm, mfderiv_eq_fderiv,
     mfderiv_comp x (U0.chart.mdifferentiableAt (by simp) j) toFour.differentiableAt.mdifferentiableAt,
     mfderiv_eq_fderiv, toFour.fderiv] at K
 change ((S₀.sheet.pushforward U0.chart.symm).frame (toFour x)).comp _ = _
 apply ContinuousLinearMap.ext; intro y; rw [S₀.sheet.pushforward_frame _ j]; change S₀.sheet.frame p _ = r⁻¹ • _; rw [δ]; exact congrArg (r⁻¹ • orientedNormal i ·) (DFunLike.congr_fun K y).symm

end PairMotion
end SectorPlacement

end

end OAI.Geometry.Skein

namespace OAI.Geometry.Skein

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold _root_.Topology
  TopologicalSpace
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix DirectSum
open Skein SeparatingCut SeparatingCut.Straightening EulerShift
noncomputable section

namespace SectorPlacement
open NormalFraming Real Complex Metric OAI.Topology.AlexanderSpanier TubePlacement TubeSlices
  TubeSlices.DiskCenters RimStraightening SectorModel SectorModel.DiskPairs
open RadialCoordinates SeparatingCut.FrameField CoreLoop SectorModel.TorusFilling DiskReading
  BallSplitting
open CircleCoordinates.ComplexCoordinates
open scoped NormalFraming.PolarTube
open ExoticSphere.ParallelCore Sector Sector.Region Sector.Meridian Sector.Meridian.Arc
  Sector.Meridian.Transport Sector.Meridian.Transport.Bidegree
open scoped Sector.Meridian Sector.Meridian.Arc
open BallPattern SectorModel.SectorChart SectorModel.ProductSurface SectorModel.Tangle
open SectorGluing
local notation "U"=> _root_.OAI.Geometry.Skein.Sector.Meridian.Arc
local notation "Π"=> NormalFraming.PolarTube.Tube
variable {S : SeparatingCut.Ambient}
local notation "R" => Tube.tubeRadius
local notation "w"=> Tube.tubeRadius_lt_one
local notation "E" => Tube.outerRadius_lt_tubeRadius
variable {T : FramedTube S.X} {t r : ℝ} {u : U}
open CoreLoop.ClosedEvaluation

namespace PairMotion
open TubePlacement.ParallelTori TubePlacement.AdaptedCharts TubeSlices.ChartRadius
  BallPattern.Conormal BallPattern.BallChart TubePlacement.ComplementaryArc
local notation "h" => Tangle.width
abbrev AdaptedAt (T : FramedTube S.X) (u : U) (t : ℝ) :=
  AdaptedCharts.AdaptedAt S (A := (fullSlice S).piece) (u.complement.path T) t

structure Placement (T : FramedTube S.X) (u : U) (t r : ℝ) where
    adaptedAt : PairMotion.AdaptedAt T u t
    collarWidth : ℝ
    offset : ℂ
    fiberMotion : FiberMotion T offset r sectorRadius
    scaledChart : ScaledChart adaptedAt (definingMap adaptedAt) collarWidth h r offset 2
    radialBounds : SectorChart.RadialBounds collarWidth r offset

namespace Placement
variable (M : PairMotion.Placement T u t r)

abbrev movedPair := M.fiberMotion.movedPair («U»:=u) R w E

abbrev chart (M : PairMotion.Placement T u t r) := M.scaledChart.adaptedChart

abbrev pullback := RimStraightening.pullback M.chart M.movedPair

abbrev pattern : AnnuliAndDisks M.scaledChart.layout M.pullback :=
  M.fiberMotion.annuliAndDisks u M.scaledChart le_rfl R w E Subinterval.half_le_sectorRadius

private theorem nonempty_framedLayout (M : PairMotion.Placement T u t r) :
    Nonempty (BallChart.FramedLayout M.pattern) := by
 obtain ⟨K, u⟩ := PairMotion.exists_prescribedFrame (u := u) M.fiberMotion M.scaledChart; exact u.nonempty_framedLayout (Eq.mpr (congrArg (SectorChart.RadialBounds M.collarWidth r) (M.scaledChart.offset_eq)) M.radialBounds)

def framedLayout (M : PairMotion.Placement T u t r) : BallChart.FramedLayout M.pattern :=
  Classical.choice M.nonempty_framedLayout

variable (b : Subinterval u.complement t r)
local notation "P" => M.scaledChart
local notation "J"=> M.scaledChart.layout
local notation "φ"=> M.fiberMotion.move.f
private lemma radialBounds_offset :
    SectorChart.RadialBounds M.collarWidth r M.scaledChart.layout.offset :=
  Eq.mpr (congrArg (SectorChart.RadialBounds M.collarWidth r) (M.scaledChart.offset_eq))
    M.radialBounds

include b in
lemma map_chart (x:Π) (p : x.2 ∈ openBox) : (φ) (b.chart T x) = M.chart.chart (SectorChart.chart J x) := by
 let z := x.2; have p : ‖z.2‖ ≤ sectorRadius := (mem_ball_zero_iff.mp p.2).le
 rw [SectorChart.chart_apply, show (Subinterval.chart T b) x = u.complement.path T (t+r*z.1, x.1, TubePlacement.complexCoords.symm z.2) from rfl]; erw [M.fiberMotion.map_sectorPoint P z p];
 have a : ChartRadius.InCollar M.collarWidth r M.offset z :=
   radius_bound J M.radialBounds_offset z (openBox_subset (show x.2 ∈
         openBox from by assumption)) |> fun v => ( P).offset_eq ▸ v
 rw [show chartPoint M.collarWidth Tangle.width r (M.scaledChart.layout.offset) M.adaptedAt.rotation x.2 x.1 = chartPoint M.collarWidth Tangle.width r M.offset M.adaptedAt.rotation x.2 x.1 from (congrArg (fun v => chartPoint M.collarWidth Tangle.width r v M.adaptedAt.rotation x.2 x.1) M.scaledChart.offset_eq)]; exact ((P).chart_agreement x.1 a).symm

lemma map_chartImage {W : Set SectorModel.Ambient} (i : W ⊆ openBox) :
    φ '' b.chartImage T W = M.chart.chart '' (SectorChart.chart J '' Rotation.cylinder W) := by
 rw [Subinterval.chartImage, image_image, image_image]; exact EqOn.image_eq (fun x t => map_chart M b _ (i t.2))

include b
lemma coreBand_subset : φ '' ComplementaryArc.coreBand T u t r ⊆ (M.chart.ball 0).inside := by
 rw [(M.chart).inside, Real.exp_zero, show ComplementaryArc.coreBand T u t r =
     b.chartImage T _ from (b.chartImage_coreBox T).symm, M.map_chartImage b
     ((core_subset_interior.trans interior_subset).trans SectorChart.innerBox_subset)]
 exact image_mono (FramedPattern.innerStrip_subset_disk _ M.radialBounds_offset)
include b
set_option maxHeartbeats 1500000 in

def complementaryPlacement : ComplementaryArc.Placement T u R w E (1/10) t := {
 adaptedAt := M.adaptedAt
 collarWidth := M.collarWidth
 scale := Tangle.width
 radius := r
 motionRadius := sectorRadius
 offset := M.offset
 scaledChart := M.scaledChart
 fiberMotion := M.fiberMotion
 le_motionRadius:= by norm_num [Tube.tubeRadius,sectorRadius,radius]
 halfWidth_pos:=by norm_num
 interval_subset := b.innerInterval_subset
 band_subset := M.coreBand_subset b
 straightening := Classical.choice (RimStraightening.Straightening.nonempty_straightening M.chart M.movedPair M.pattern 1 zero_lt_one (by rw [show M.movedPair.slots=[] from ?_,bodies_nil]; simp; rw [movedPair,ParallelTori.FiberMotion.movedPair,Filling.push_slots,ParallelTori.slots_pairedFilling,List.map_nil])) }

end Placement
end PairMotion
end SectorPlacement

end

end OAI.Geometry.Skein

namespace OAI.Geometry.Skein

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold _root_.Topology
  TopologicalSpace
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix DirectSum
open Skein SeparatingCut SeparatingCut.Straightening EulerShift
noncomputable section

namespace SectorPlacement
open NormalFraming Real Complex Metric OAI.Topology.AlexanderSpanier TubePlacement TubeSlices
  TubeSlices.DiskCenters RimStraightening SectorModel SectorModel.DiskPairs
open RadialCoordinates SeparatingCut.FrameField CoreLoop SectorModel.TorusFilling DiskReading
  BallSplitting
open CircleCoordinates.ComplexCoordinates
open scoped NormalFraming.PolarTube
open ExoticSphere.ParallelCore Sector Sector.Region Sector.Meridian Sector.Meridian.Arc
  Sector.Meridian.Transport Sector.Meridian.Transport.Bidegree
open scoped Sector.Meridian Sector.Meridian.Arc
open BallPattern SectorModel.SectorChart SectorModel.ProductSurface SectorModel.Tangle
open SectorGluing
local notation "U"=> _root_.OAI.Geometry.Skein.Sector.Meridian.Arc

variable {S : SeparatingCut.Ambient}

local notation "E" => Tube.outerRadius_lt_tubeRadius
variable {T : FramedTube S.X} {t r : ℝ} {u : U}
open CoreLoop.ClosedEvaluation

namespace PairMotion.Placement
open TubePlacement.ParallelTori TubePlacement.AdaptedCharts TubeSlices.ChartRadius
  BallPattern.BallChart TubePlacement.ComplementaryArc BallSplitting.Substitution
  Sector.Region.Filling ComplementaryArc
local instance (S:SeparatingCut.Ambient) : TopologicalSpace.MetrizableSpace S.X:= Manifold.metrizableSpace (𝓡 4) S.X

variable (M : PairMotion.Placement T u t r) (b : Subinterval u.complement t r)
local notation "J"=> M.scaledChart.layout
local notation "C"=> M.chart

variable {F : ComplementFilling T u} (p : Localization.LocalizedIn F (coreBand T u t r)) (χ : Bool)

abbrev chartSurface := (SectorModel.chartSurface J χ false).pushforward (C).chart

include p

omit p

abbrev numPairs := M.scaledChart.layout.numPairs

abbrev fillings (i : Fin M.numPairs) := M.framedLayout.fillings.filling i

abbrev port (i : Fin M.numPairs) : EmbeddedBall S.orientation :=
  (M.fillings i).port.place (C).chart (C).preserves_orientation ((C).source_eq.symm ▸ subset_univ _)

end PairMotion.Placement

end SectorPlacement

end

end OAI.Geometry.Skein

namespace OAI.Geometry.Skein.DiskChart

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold _root_.Topology
  TopologicalSpace
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix DirectSum
open Skein SeparatingCut SeparatingCut.Straightening EulerShift
noncomputable section

open NormalFraming Real Complex Metric OAI.Topology.AlexanderSpanier TubePlacement TubeSlices
  TubeSlices.DiskCenters RimStraightening SectorModel SectorModel.DiskPairs
open RadialCoordinates SeparatingCut.FrameField CoreLoop SectorModel.TorusFilling DiskReading
  BallSplitting
open CircleCoordinates.ComplexCoordinates
open scoped NormalFraming.PolarTube
open ExoticSphere.ParallelCore Sector Sector.Region Sector.Meridian Sector.Meridian.Transport
open scoped Sector.Meridian Sector.Meridian.Arc
open BallPattern SectorModel.SectorChart SectorModel.ProductSurface SectorModel.Tangle
local notation "A"=> _root_.OAI.Geometry.Skein.Sector.Meridian.Arc

abbrev sector (a : A) : Set AmbientSpace := openShell a (-a.hi)

abbrev chart (a : A) (P : AxisChart) := P.radialChart (-a.hi)

structure SurroundingChart (a : A) (P : AxisChart) extends BallChart where
    target_subset : toBallChart.chart.target ⊆ openShell a (-a.hi)
    covers_sector (p : ℝ × OpenSolidTorus) (i : p.1 ∈ a.interiorInterval) : DiskChart.chart a P p ∈ toBallChart.chart.target

end

end OAI.Geometry.Skein.DiskChart

namespace OAI.Geometry.Skein.DiskChart

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold _root_.Topology
  TopologicalSpace
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix DirectSum
open Skein SeparatingCut SeparatingCut.Straightening EulerShift
noncomputable section

open NormalFraming Real Complex Metric OAI.Topology.AlexanderSpanier TubePlacement TubeSlices
  TubeSlices.DiskCenters RimStraightening SectorModel SectorModel.DiskPairs
open RadialCoordinates SeparatingCut.FrameField CoreLoop SectorModel.TorusFilling DiskReading
  BallSplitting
open CircleCoordinates.ComplexCoordinates
open scoped NormalFraming.PolarTube
open ExoticSphere.ParallelCore Sector Sector.Region Sector.Meridian Sector.Meridian.Transport
open scoped Sector.Meridian Sector.Meridian.Arc
open BallPattern SectorModel.SectorChart SectorModel.ProductSurface SectorModel.Tangle
local notation "A"=> _root_.OAI.Geometry.Skein.Sector.Meridian.Arc

open RadialCoordinates Manifold.SupportedIsotopy BallIsotopy Manifold.IsotopyExtension
open OAI.Geometry.Skein.ProductCharts (translate)
local notation "R"=> ℝ × OpenSolidTorus
local notation "℘"=> ℝ × SolidTorusModel
local notation "W" => Euclidean 2
variable (a : A) (P : AxisChart) (y : ℂ) (r : ℝ)
local notation "C"=> DiskChart.chart a P
namespace FiberMotion

variable {K : Set W} (s : Family W K)

structure Dilation (a : A) (P : AxisChart) (y : ℂ) (r : ℝ) where
 diffeo : AmbientSpace ≃ₘ[ℝ]AmbientSpace
 orientationPreserving : OrientationPreserving diffeo
 cylinderMap : R≃ₘ⟮𝓘(ℝ,℘), 𝓘(ℝ,℘)⟯ R
 preserves_norm x : ‖diffeo x‖ = ‖x‖
 chart_commutes (x : R) : diffeo (DiskChart.chart a P x) = DiskChart.chart a P (cylinderMap x)
 preserves_height (x : R) : (cylinderMap x).1 = x.1
 -- No need beyond heights.
 affine_on_sector (x : R) : x.1 ∈ a.interiorInterval→ ‖x.2.2‖ < 1→cylinderMap x = (x.1, x.2.1, TubePlacement.complexCoords.symm y +r • x.2.2)

end FiberMotion

end

end OAI.Geometry.Skein.DiskChart

namespace OAI.Geometry.Skein.DiskChart

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold _root_.Topology
  TopologicalSpace
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix DirectSum
open Skein SeparatingCut SeparatingCut.Straightening EulerShift
noncomputable section

open NormalFraming Real Complex Metric OAI.Topology.AlexanderSpanier TubePlacement TubeSlices
  TubeSlices.DiskCenters RimStraightening SectorModel SectorModel.DiskPairs
open RadialCoordinates SeparatingCut.FrameField CoreLoop SectorModel.TorusFilling DiskReading
  BallSplitting
open CircleCoordinates.ComplexCoordinates
open scoped NormalFraming.PolarTube
open ExoticSphere.ParallelCore Sector Sector.Region Sector.Meridian Sector.Meridian.Transport
open scoped Sector.Meridian Sector.Meridian.Arc
open BallPattern SectorModel.SectorChart SectorModel.ProductSurface SectorModel.Tangle
local notation "A"=> _root_.OAI.Geometry.Skein.Sector.Meridian.Arc
local notation "Π"=> NormalFraming.PolarTube.Tube
open FiberMotion NormalFraming.Rotation TubePlacement.AdaptedCharts TubeSlices.ChartRadius
variable {a : A} {P : AxisChart}
namespace SurroundingChart
local notation "Q"=> DiskChart.chart a P

lemma mem_source (p : ℝ×OpenSolidTorus) : p ∈ (Q).source := by simp [DiskChart.chart]

end SurroundingChart
local notation "C"=> DiskChart.chart a P
local notation "U"=> ℝ × OpenSolidTorus

structure AdaptedAt (a : A) (P : AxisChart) (t : ℝ) where
 ballChart : SurroundingChart a P
 rotation : NormalRotation
 agrees_near_core (x : Circle) : ∀ᶠ y:Π in 𝓝 (NormalFraming.PolarTube.zeroSection x), DiskChart.chart a P (AdaptedCharts.sectorCoords t y) = ballChart.chart (NormalFraming.PolarTube.twistedChart rotation.phase rotation.orientation y)

namespace AdaptedAt
variable {t r : ℝ} (c : DiskChart.AdaptedAt a P t)

local notation "Γ"=> c.ballChart
abbrev embedding (x : ComplexPlanePair) := c.ballChart.chart (toFour x)

lemma smooth_embedding : ContDiff ℝ ∞ c.embedding :=
  contDiff_iff_contDiffAt.mpr (fun x => (((Γ).chart.contMDiffAt
          ((Γ).toBallChart.mem_source _)).contDiffAt).comp x toFour.contDiff.contDiffAt)

abbrev normalCoord (v : AmbientSpace) : ℂ := TubePlacement.complexCoords (((C).symm v).2.2)

private abbrev innerTube (_x : AmbientSpace) := P.closedImage a (-a.hi) (3/4)

lemma smoothAt_normalCoord {x : AmbientSpace} (v : x ∈ (C).target) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (normalCoord (P := P) (a := a)) x := by
 have q:ContMDiff 𝓘(ℝ,ℝ ×SolidTorusModel) 𝓘(ℝ,ℂ) ∞ (fun x:ℝ×OpenSolidTorus=> TubePlacement.complexCoords x.2.2):= by rw [modelWithCornersSelf_prod,modelWithCornersSelf_prod]; exact (TubePlacement.complexCoords.contDiff.contMDiff.comp contMDiff_snd.snd)
 exact q.contMDiffAt.comp x ((C).symm.contMDiffAt v)

lemma normalCoord_chart (p : ℝ×OpenSolidTorus) :
    normalCoord (P := P) (a := a) (C p) = TubePlacement.complexCoords p.2.2 :=
  congrArg (fun x : ℝ×OpenSolidTorus => TubePlacement.complexCoords x.2.2)
    ( (C).symm_apply_apply (SurroundingChart.mem_source _))

private lemma mem_tube_iff {x : AmbientSpace} (p : x ∈ sector a) {W : ℝ} :
    x ∈ P.closedImage a (-a.hi) W ↔ x ∈ (C).target ∧ ‖normalCoord (P := P) (a := a) x‖ ≤ W := by
 constructor
 · rintro ⟨z, h, rfl⟩; refine ⟨(C).mem_target (SurroundingChart.mem_source _), ?_⟩; rw [show _ = _ from normalCoord_chart (a := a) (P := P) z, TubePlacement.norm_complexCoords]; exact mem_closedBall_zero_iff.mp h.2
 intro ⟨h, u⟩; obtain ⟨x, q, rfl⟩ := (C).toPartialEquiv.surjOn h; rw [normalCoord_chart, TubePlacement.norm_complexCoords] at u; exact mem_image_of_mem (C) ⟨Ioo_subset_Icc_self ((P.radialChartOpenShell a (-a.hi)).1 p), mem_closedBall_zero_iff.mpr u⟩

def definingMap (c : DiskChart.AdaptedAt a P t) : TubeSlices.DefiningMap where
 domain := c.embedding ⁻¹' (DiskChart.chart a P).target
 toFun := (normalCoord (P := P) (a := a)) ∘ c.embedding
 isOpen_domain := (DiskChart.chart a P).open_target.preimage c.smooth_embedding.continuous
 smoothAt x h := (smoothAt_normalCoord h).contDiffAt.comp x c.smooth_embedding.contDiffAt
 radius := 3/4
 radius_pos:=by norm_num
 isClosed_tube := by
   rw [show _∩ _ = c.embedding ⁻¹' P.closedImage a (-a.hi) (3/4) from ?_]; apply IsClosed.preimage c.smooth_embedding.continuous (P.closedImage_closed ..)
   ext x; let h : c.embedding x ∈ sector a := c.ballChart.target_subset (c.ballChart.chart.mem_target (c.ballChart.toBallChart.mem_source _)); change (_ ∧ (normalCoord (a := a) (P := P) (c.embedding x)) ∈ closedBall 0 (3/4 : ℝ)) ↔ _; rw [mem_closedBall_zero_iff]; exact (mem_tube_iff h).symm

structure CollarAgreement (ε : ℝ) (c : DiskChart.AdaptedAt a P t) :
    Prop extends CollarModel ε c.rotation c.definingMap where
 chart_agrees (x:Circle)(m:ℝ) (w:ℂ) : |Real.exp m-1| ≤5*ε→ ‖w‖≤5*ε→ c.embedding (c.rotation.polarFrame x m w)=(DiskChart.chart a P) (AdaptedCharts.sectorCoords t (x,m,w))

end AdaptedAt

end

end OAI.Geometry.Skein.DiskChart

namespace OAI.Geometry.Skein.DiskChart

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold _root_.Topology
  TopologicalSpace
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix DirectSum
open Skein SeparatingCut SeparatingCut.Straightening EulerShift
noncomputable section

open NormalFraming Real Complex Metric OAI.Topology.AlexanderSpanier TubePlacement TubeSlices
  TubeSlices.DiskCenters RimStraightening SectorModel SectorModel.DiskPairs
open RadialCoordinates SeparatingCut.FrameField CoreLoop SectorModel.TorusFilling DiskReading
  BallSplitting
open CircleCoordinates.ComplexCoordinates
open scoped NormalFraming.PolarTube
open ExoticSphere.ParallelCore Sector Sector.Region Sector.Meridian Sector.Meridian.Transport
open scoped Sector.Meridian Sector.Meridian.Arc
open BallPattern SectorModel.SectorChart SectorModel.ProductSurface SectorModel.Tangle
local notation "A"=> _root_.OAI.Geometry.Skein.Sector.Meridian.Arc

open FiberMotion NormalFraming.Rotation TubePlacement.AdaptedCharts TubeSlices.ChartRadius
variable {a : A} {P : AxisChart}

variable {t r : ℝ}

structure ScaledChart (a : A) (P : AxisChart) (t r : ℝ) where
 adaptedAt : DiskChart.AdaptedAt a P t
 collarWidth : ℝ
 collarAgreement : adaptedAt.CollarAgreement collarWidth
 layout : PairedLayout collarWidth adaptedAt.rotation adaptedAt.definingMap r
 scaledLayout : Conormal.ScaledLayout layout 2
 dilation : Dilation a P layout.offset r
 radialBounds : SectorChart.RadialBounds collarWidth r layout.offset

end

end OAI.Geometry.Skein.DiskChart

namespace OAI.Geometry.Skein

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold _root_.Topology
  TopologicalSpace
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix DirectSum
open Skein SeparatingCut SeparatingCut.Straightening EulerShift
noncomputable section

namespace SectorPlacement
open NormalFraming OAI.Topology.AlexanderSpanier TubePlacement TubeSlices TubeSlices.DiskCenters
  RimStraightening SectorModel SectorModel.DiskPairs
open RadialCoordinates SeparatingCut.FrameField CoreLoop SectorModel.TorusFilling DiskReading
  BallSplitting
open ExoticSphere.ParallelCore Sector Sector.Region Sector.Meridian Sector.Meridian.Arc
  Sector.Meridian.Transport Sector.Meridian.Transport.Bidegree
open scoped Sector.Meridian Sector.Meridian.Arc
open BallPattern SectorModel.ProductSurface
open CoreLoop.ClosedEvaluation
local notation "U"=> _root_.OAI.Geometry.Skein.Sector.Meridian.Arc
variable {S : SeparatingCut.Ambient} {T : FramedTube S.X} {Q P : Region S} {t r : ℝ}
local notation "E●" => PhasedBoundaryLink.empty SectorPlacement.sectorRadius
open Sector.Region.Filling
namespace EmptySector

protected abbrev region (T : FramedTube S.X) (u : U) : Region S :=
  u.complement.phasedSector T SectorPlacement.sectorRadius_lt_one E● E●

variable (T) (u : U)

variable [PreconnectedSpace S.X]
local instance : TopologicalSpace.MetrizableSpace S.X:= Manifold.metrizableSpace (𝓡 4) S.X

end EmptySector

end SectorPlacement

end

end OAI.Geometry.Skein
