import OAI.Geometry.Skein.FiberContraction
import OAI.Geometry.Skein.SignedMovie.StandardLabels
import OAI.Geometry.Skein.TubeSlices

/-!
A fiber motion places parallel tori in an adapted ball chart and identifies their boundary link.
-/

namespace OAI.Geometry.Skein.SectorGluing

open scoped ContDiff _root_.Topology _root_.Manifold Function Real
open Function Set Filter Manifold.PartialDiffeomorph Skein
open SeparatingCut DiskReading CoreLoop BallSplitting CoreLoop.ClosedEvaluation
open ExoticSphere.ParallelCore Sector Sector.Region Sector.Meridian Sector.Meridian.Arc
open scoped Sector.Meridian Sector.Meridian.Arc

noncomputable section

variable {S : Ambient}

variable (T : FramedTube S.X) {R : ℝ}

def meridionalBand (R : ℝ) (U : Arc) (x y : ℝ) := U.path T '' (Icc x y ×ˢ closedTube R)

end

end OAI.Geometry.Skein.SectorGluing

/-! Marks with arbitrarily tangled halves, including when there's cancellation between the (h,q)
carried by the two halves. -/

namespace OAI.Geometry.Skein.SectorGluing

open scoped ContDiff _root_.Topology _root_.Manifold Function Real DirectSum TensorProduct
open Function Set Filter Manifold.PartialDiffeomorph Skein
open SeparatingCut DiskReading BallSplitting CoreLoop BallSplitting.Substitution
  CoreLoop.ClosedEvaluation
open ExoticSphere.ParallelCore Sector Sector.Region Sector.Region.Filling Sector.Meridian
  Sector.Meridian.Arc Sector.Meridian.Transport Sector.Meridian.Transport.Bidegree

noncomputable section

variable {S : Ambient}

variable (T : FramedTube S.X) {R : ℝ} (h : R < 1) (D : PhasedBoundaryLink R)

abbrev SectorFilling (Z : Arc) := Region.Filling (Z.phasedSector T h D D)

abbrev identityFilling (Z : Arc) : SectorFilling T h D Z := (D.sectorId T h Z).underlying

lemma identity_slots (Z : Arc) : (identityFilling T h D Z).slots = [] := rfl

variable (U : Arc)

abbrev close (F : SectorFilling T h D U.complement) (G : SectorFilling T h D U) :=
    Tube.Filling.extendByEmpty ((U.completes_complement.phasedGluing T h D D).glueFilling F G)

lemma slots_close (F : SectorFilling T h D U.complement) (G : SectorFilling T h D U) :
    (close T h D U F G).slots = F.slots ++ G.slots :=
  Tube.Filling.extendByEmpty_slots _

end

end OAI.Geometry.Skein.SectorGluing

namespace OAI.Geometry.Skein.RimStraightening

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix
open Skein SeparatingCut SeparatingCut.Straightening
open ExoticSphere.ParallelCore Sector Sector.Region
noncomputable section

open BallSplitting EulerShift OAI.Topology.AlexanderSpanier
open DiskReading CoreLoop BallSplitting.Substitution
open TubeSlices.DiskCenters TubeSlices
set_option maxRecDepth 4000
variable {S : Ambient} {A : Region S}
section
variable (f : EmbeddedBall S.orientation) (v : S.X≃ₘ⟮𝓡 4, 𝓡 4⟯ S.X)

private lemma mapsTo_interior {x} (q : x ∈ f.inside) (e : v x = x) (p : EqOn v id f.boundary) :
    MapsTo v f.inside f.inside := by
 have i : IsPreconnected f.inside :=
   (convex_ball (0 : AmbientSpace) 1).isPreconnected.image f.chart (f.chart.continuousOn.mono
       (Metric.ball_subset_closedBall.trans f.disk_subset_source))
 let U := v '' f.inside; have h : U ⊆ f.inside∪f.bodyᶜ := by
   rintro _ ⟨y, s, rfl⟩; by_cases w : v y ∈ f.body; swap; exact Or.inr w
   refine Or.inl ((f.body_eq ▸ w : _).resolve_right (fun c => Set.disjoint_left.mp
         f.inside_disj_boundary s ?_))
   exact v.injective (show v y = v (v y) from (p c).symm) ▸ c
 have h : U ⊆ f.inside :=
   (i.image v v.continuous.continuousOn).subset_left_of_subset_union f.inside_open
     f.body_closed.isOpen_compl (Set.disjoint_left.mpr (fun _ p h => h (f.inside_sub p))) h
     ⟨x, ⟨x, q, e⟩, q⟩
 exact fun _ k => h (mem_image_of_mem v k)

end

variable {B : TubeSlices.DefiningMap} {P : NormalRotation} {ε r : ℝ} {J : PairedLayout ε P B r}

abbrev pullback (T : RadialChart S A) (F : Region.Filling A) := F.sheet.pushforward T.chart.symm

variable (T : RadialChart S A) (F : Region.Filling A)
  (p : AnnuliAndDisks J (RimStraightening.pullback T F))
local notation "□"=>T.ball 0

lemma port_chart (x : AmbientSpace) : (□).chart x = T.chart x := by
  change T.chart (Real.exp 0 • x) = _; simp

def PreservesInterior (m : PositiveDiffeomorph S) : Prop :=
  ∀ x : S.X, m.f x ∈ (T.ball 0).inside ↔ x ∈ (T.ball 0).inside

structure Straightening (J : PairedLayout ε P B r)
    (p : AnnuliAndDisks J (RimStraightening.pullback T F)) (v : ℝ) where
  move : PositiveDiffeomorph S
  supported_in_collar : move.IsotopicIn (T.radialBand (Icc (-v) v))
  supported_in_free : move.IsotopicIn A.freeRegion
  preservesInterior : PreservesInterior T move
  fixes_rim x : x ∈ (T.ball 0).boundary→ move.f x = x
  fillingSplit : BallCut (F.push move supported_in_free.within) ((F.push move supported_in_free.within).slots) [] (T.ball 0) p.boundaryLink

namespace Straightening

private lemma exists_matchingLink {J : PairedLayout ε P B r}
    (p : AnnuliAndDisks J (RimStraightening.pullback T F)) :
   ∃ w : RegularSlice (F.sheet.pushforward T.cylinderChart.symm) 0,
     RadialChart.Straighten.link T F w = p.boundaryLink := by
 let Y : FramedSubmanifold CylinderModel SphereCylinder 2 :=
   RadialTransversality.radialPullback (RimStraightening.pullback T F)
 have m : F.sheet.pushforward T.cylinderChart.symm = Y :=
   (FramedSubmanifold.pushforward_pushforward F.sheet T.chart.symm
       RadialCoordinates.radial.symm).symm
 let v := p.transverse_sphere; let w : RegularSlice (F.sheet.pushforward T.cylinderChart.symm) 0 := m ▸ v
 have z : ∀ (s t:FramedSubmanifold CylinderModel SphereCylinder 2) (p:RegularSlice s 0)(q:RegularSlice t 0), s=t → p.strand=q.strand:= fun s t p q u=> by cases u; rfl
 exact ⟨w, FramedLink.ext (z _ _ w v m)⟩

lemma nonempty_straightening (δ : ℝ) (u : 0 < δ) (i : Disjoint (T.ball 0).body (bodies F.slots)) :
    Nonempty (RimStraightening.Straightening T F J p δ) := by
 obtain ⟨w, W⟩ := exists_matchingLink T F p
 let C : Set SphereCylinder := Icc (-δ) δ ×ˢ univ
 obtain ⟨m, pay, f, g, h⟩ :=
   Straightening.realize_by_isotopy (P := Euclidean 3) T.cylinderChart w (show C ⊆
       _ from T.cylinderChart_source.symm ▸ subset_univ _) (Icc_mem_nhds (neg_lt_zero.mpr u) u)
     isCompact_Icc w.closed.isCompact isOpen_univ (subset_univ _)
 have t : m.IsotopicIn A.freeRegion := pay.mono (by rintro _ ⟨x, h, rfl⟩; exact T.target_subset (T.chart.mem_target (by simp [T.source_eq])))
 have k : EqOn m.f.symm id (□).boundary := by
    rintro _ ⟨x,v,rfl⟩; let P:ThreeSphere:=⟨x,v⟩; have a : T.cylinderChart (0,P)=(□).chart x:= by rw [port_chart];exact congrArg T.chart (RadialTransversality.radial_zero P)
    change m.f.symm _ = _; rw [←a]; exact ((h P (by simp)).self_of_nhds).trans (congrArg T.cylinderChart (g P).tag_id)
 have c : EqOn m.f id (□).boundary :=
   fun x u => m.f.symm.injective ((m.f.symm_apply_apply x).trans (k u).symm)
 let x:= T.chart 0; have o : x∈ (T.ball 0).inside:= by rw [T.inside]; exact mem_image_of_mem _ (by simp )
 have a : x ∉ T.cylinderChart '' C := by
   rintro ⟨y, h, f⟩; exact radial_ne_zero y (T.chart.injOn_source (T.source_eq.symm ▸ Set.mem_univ _) (T.source_eq.symm ▸ Set.mem_univ _) f)
 have e := pay.within.apply a
 have v : PreservesInterior T m :=
   fun x => ⟨fun h => m.f.symm_apply_apply x ▸ mapsTo_interior (□) m.f.symm o
       ((congrArg m.f.symm e.symm).trans (m.f.symm_apply_apply _)) k h, fun h => mapsTo_interior
       (□) m.f o e c h⟩
 let H := F.push m t.within
 refine ⟨m, pay, t, v, (fun x u => c u), ⟨T.ball_subset 0,
       rfl, by simp, ?_, W ▸ RadialChart.Straighten.aligned T F w f t.within g (fun x => h x (by simp))⟩⟩
 · rw [Filling.push_slots, push_bodies]; refine Set.disjoint_right.mpr ?_; rintro _ ⟨y, u, rfl⟩ B; apply Set.disjoint_right.mp i u
   rw [(□).body_eq] at B ⊢; rcases B with B|B
   exact Or.inl ((v _).1 B)
   exact Or.inr (m.f.injective (show m.f (m.f y) = m.f y from c B) ▸ B)

end Straightening

end

end OAI.Geometry.Skein.RimStraightening

namespace OAI.Geometry.Skein.TubePlacement

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix
open Skein SeparatingCut
open DiskReading ExoticSphere.ParallelCore Sector Sector.Region Sector.Meridian
open scoped Sector.Meridian Sector.Meridian.Arc
noncomputable section

open CircleCoordinates CircleCoordinates.ComplexCoordinates Real Metric
open TubeSlices TubeSlices.SmallWidth TubeSlices.DefiningMap
variable {S : Ambient} {A : Region S}

abbrev CylinderChart :=
  Manifold.SmoothPartialEquiv (ℝ×SolidTorusModel) AmbientSpace (ℝ×OpenSolidTorus) S.X

open OAI.Geometry.Skein.ProductCharts (axes)

def complexCoords : Euclidean 2≃L[ℝ]ℂ := axes.trans Complex.equivRealProdCLM.symm

lemma complexCoords_apply (q : Euclidean 2) : complexCoords q = Complex.mk (q 0) (q 1) := rfl

lemma norm_complexCoords (q : Euclidean 2) : ‖complexCoords q‖ = ‖q‖ := by
 apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp; rw [EuclideanSpace.norm_sq_eq (x := q), complexCoords_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [Fin.sum_univ_succ, Real.norm_eq_abs, pow_two]

lemma complexCoords_core (q : Bool) :
    complexCoords (parallelPoint q).val = (ParallelTori.axis 0 q : ℂ) := by
  apply Complex.ext <;> simp [complexCoords_apply, parallelPoint, ParallelTori.coord]

open NormalFraming NormalFraming.Rotation
open scoped NormalFraming.PolarTube
namespace AdaptedCharts

abbrev sectorCoords (t : ℝ) (x : NormalFraming.PolarTube.Tube) : ℝ× OpenSolidTorus :=
  (t+x.2.2.re, x.1, complexCoords.symm (Complex.mk x.2.1 x.2.2.im))

variable (t : ℝ)

variable (U : BallSplitting.RadialChart S A) (f : AmbientSpace ≃ₘ[ℝ]AmbientSpace)

def rechart (u : NormalFraming.PolarTube.PreservesOrientation f) :
    BallSplitting.RadialChart S A where
 chart := f.toPartialDiffeomorph.trans U.chart
 source_eq := by simp [U.source_eq]
 target_subset := by
    rw [trans_target]; exact inter_subset_left.trans U.target_subset
 preserves_orientation := (Manifold.ChartOrientation.standard AmbientSpace).preservesOrientation_comp u U.preserves_orientation

lemma rechart_apply (v : ComplexPlanePair≃ₘ[ℝ]ComplexPlanePair) (j : OrientationPreserving v)
    (x : ComplexPlanePair) :
    (rechart U (OrientationPreserving.conjugate v toFour) (j.conj toFour |>.posOn)).chart
      (toFour x) = U.chart (toFour (v x)) := by
 change U.chart (toFour (v (toFour.symm _))) = _; rw [toFour.symm_apply_apply]

-- Actual chart coherence on the band.
variable {U} (C : CylinderChart (S := S))

structure AdaptedAt (S : Ambient) {A : Region S} (C : CylinderChart (S := S)) (t : ℝ) where
    rotation : NormalRotation
    ballChart : BallSplitting.RadialChart S A
    agrees_near_core (x : Circle) : ∀ᶠ y in 𝓝 (NormalFraming.PolarTube.zeroSection x), sectorCoords t y ∈ C.source ∧ ballChart.chart (NormalFraming.PolarTube.twistedChart rotation.phase rotation.orientation y) = C (sectorCoords t y)

end AdaptedCharts

end

end OAI.Geometry.Skein.TubePlacement

namespace OAI.Geometry.Skein.TubePlacement

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix
open Skein SeparatingCut
open DiskReading ExoticSphere.ParallelCore Sector Sector.Region Sector.Meridian
open scoped Sector.Meridian Sector.Meridian.Arc
noncomputable section

open CircleCoordinates CircleCoordinates.ComplexCoordinates Real Metric
open TubeSlices TubeSlices.SmallWidth TubeSlices.DefiningMap
variable {S : Ambient} {A : Region S}
namespace AdaptedCharts
variable {t ε : ℝ} {C : CylinderChart (S := S)}

namespace AdaptedAt
variable (H : AdaptedAt S (A := A) C t)

abbrev embedding (x : ComplexPlanePair) := H.ballChart.chart (toFour x)

lemma smooth_embedding : ContMDiff 𝓘(ℝ, ComplexPlanePair) (𝓡 4) ∞ H.embedding :=
  fun x => (H.ballChart.chart.contMDiffAt (x := toFour x)
      (by rw [H.ballChart.source_eq]; exact Set.mem_univ _)).comp x (toFour.contDiff.contMDiff _)

structure CollarAgreement (D : DefiningMap) (ε : ℝ) : Prop extends CollarModel ε H.rotation D where
 chart_agrees (x:Circle)(c:ℝ) (w:ℂ) (a:|exp c-1| ≤5*ε)(b:‖w‖≤ 5*ε) : sectorCoords t (x,c,w) ∈ C.source ∧ H.embedding (H.rotation.polarFrame x c w)=C (sectorCoords t (x,c,w))

end AdaptedAt
variable {H : AdaptedAt S (A := A) C t} {ε d : ℝ} {V : DefiningMap} {y : ℂ} {r : ℝ}

structure ScaledChart (H : AdaptedAt S (A := A) C t) (V : DefiningMap) (ε y' r : ℝ) (y : ℂ)
    (W : ℝ) where
 collarAgreement : H.CollarAgreement V ε
 layout : PairedLayout ε H.rotation V r
 offset_eq : layout.offset = y
 scaledLayout : ScaledLayout layout (ChartRadius.normalScale ε y' y r) W
 width_pos : 0 < y'

namespace ScaledChart
variable {g W : ℝ} (q : ScaledChart H V ε d r y W)
open TubeSlices.ChartRadius

def adaptedChart :=
  rechart H.ballChart (OrientationPreserving.conjugate q.scaledLayout.chart toFour)
    (q.scaledLayout.orientationPreserving.conj toFour|>.posOn)

lemma adaptedChart_apply (x : ComplexPlanePair) :
    q.adaptedChart.chart (toFour x) = H.embedding (q.scaledLayout.chart x) :=
  AdaptedCharts.rechart_apply H.ballChart q.scaledLayout.chart q.scaledLayout.orientationPreserving
    x

include q in
protected lemma smallOffset : SmallOffset ε V y := q.offset_eq ▸ q.layout.smallOffset

lemma adaptedChart_chartPoint {p : ChartRadius.ChartCoords} (x : Circle)
    (e : ChartRadius.InCollar ε r y p) :
    let u := ChartRadius.framePoint r y H.rotation p x; q.adaptedChart.chart (toFour (ChartRadius.chartPoint ε d r y H.rotation p x)) = H.embedding u := by
 rw [adaptedChart_apply]; exact congrArg _ (ChartRadius.chart_chartPoint q.collarAgreement.toSmallWidth q.smallOffset q.width_pos p e.1.1.le q.offset_eq q.scaledLayout x : q.scaledLayout.chart _ = _)

abbrev sectorPoint (t r : ℝ) (y : ℂ) (p : ChartRadius.ChartCoords) (x : Circle) :
    ℝ×OpenSolidTorus :=
  (t+r*p.1, x, complexCoords.symm (ChartRadius.offsetPoint r y p))
include q
lemma mem_source_and_eq {p} (x) (e : ChartRadius.InCollar ε r y p) :
    sectorPoint t r y p x ∈ C.source ∧ H.embedding (ChartRadius.framePoint r y H.rotation p x) =
      C (sectorPoint t r y p x) := by
 let h := e.1; let f := ChartRadius.offsetPoint r y p; have k := q.collarAgreement.toSmallWidth.pos
 exact q.collarAgreement.chart_agrees x f.re (ChartRadius.normalPoint r y p) (show |exp f.re-1|≤ _ from by
   rw [abs_le]; constructor <;> linarith only [(show 1-2*ε < exp f.re from h.1), (show exp f.re < 1+ε from h.2), k]) e.2.le

lemma chart_agreement {p} (x) (e : ChartRadius.InCollar ε r y p) :
    q.adaptedChart.chart (toFour (ChartRadius.chartPoint ε d r y H.rotation p x)) =
      C (sectorPoint t r y p x) :=
  (q.adaptedChart_chartPoint x e).trans (q.mem_source_and_eq x e).2

lemma annuliAndDisks (s : Region.Filling A) (w : 2 ≤ W) (h : ∀ x : ComplexPlanePair, H.embedding x ∈
      s.sheet.support ↔ x ∈ ⋃i : Bool, V.fiber (levelValue y r i)) :
    AnnuliAndDisks q.layout (RimStraightening.pullback q.adaptedChart s) := by
 apply AnnuliAndDisks.of_scaledLayout (A := q.scaledLayout) w; intro x
 have z :
     toFour x ∈ (RimStraightening.pullback q.adaptedChart s).support ↔ q.adaptedChart.chart
       (toFour x) ∈ s.sheet.support :=
   s.sheet.mem_pushforward q.adaptedChart.chart.symm (by simp [q.adaptedChart.source_eq])
 rw [z, adaptedChart_apply, h, PairedLayout.level, q.offset_eq]; simp only [mem_iUnion]; exact exists_congr (fun i => Iff.rfl)

end ScaledChart

end AdaptedCharts

end

end OAI.Geometry.Skein.TubePlacement

namespace OAI.Geometry.Skein.TubePlacement

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix
open Skein SeparatingCut
open DiskReading CoreLoop CoreLoop.ClosedEvaluation ExoticSphere.ParallelCore Sector Sector.Region
  Sector.Meridian
open scoped Sector.Meridian Sector.Meridian.Arc
noncomputable section

open CircleCoordinates CircleCoordinates.ComplexCoordinates Real Metric
open TubeSlices TubeSlices.SmallWidth TubeSlices.DefiningMap TubeSlices.ChartRadius
variable {S : Ambient} (T : FramedTube S.X) (U : Meridian.Arc)
namespace ParallelTori
open AdaptedCharts

def normalCoord (x : S.X) := complexCoords (T.chart.symm x).2

def levelTorus (y : ℂ) := T.chart.target ∩ normalCoord T ⁻¹' {y}

open ContinuousLinearMap (comp fst snd)

lemma smoothAt_normalCoord {x : S.X} (p : x ∈ T.chart.target) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, ℂ) ∞ (normalCoord T) x :=
  complexCoords.contDiff.contMDiff.contMDiffAt.comp x
    ((show ContMDiff 𝓘(ℝ, TubeModel) (𝓡 2) ∞
        Prod.snd from ParallelTori.projection_sm).contMDiffAt.comp x (T.chart.symm.contMDiffAt p))

lemma normalCoord_chart {x : TorusTube} (p : x ∈ T.chart.source) :
    normalCoord T (T.chart x) = complexCoords x.2 := by
  rw [normalCoord, T.chart.symm_apply_apply p]

lemma mem_levelTorus (x : TorusTube) (p : x ∈ T.chart.source) (y) :
    T.chart x ∈ levelTorus T y ↔ y = complexCoords x.2 := by
 change T.chart x ∈ _ ∧ normalCoord T _ = y ↔ _; rw [and_iff_right (T.chart.mem_target p), normalCoord_chart T p]; exact eq_comm

lemma isClosed_sublevel {μ : ℝ} (h : μ < 1) :
    IsClosed (T.chart.target ∩ normalCoord T ⁻¹' closedBall 0 μ) := by
 rw [show T.chart.target ∩ normalCoord T ⁻¹' closedBall 0 μ = closedRegion T μ from ?_]; exact (compact_closedRegion T μ h).isClosed
 ext x; constructor
 · intro v; obtain ⟨x, j, rfl⟩ := T.chart.toPartialEquiv.surjOn v.1
   refine ⟨x, ⟨trivial, ?_⟩, rfl⟩; rw [mem_closedBall_zero_iff, ← norm_complexCoords, ← normalCoord_chart T j]; exact mem_closedBall_zero_iff.mp v.2
 rintro ⟨x, i, rfl⟩; refine ⟨T.chart.mem_target (closedProduct_subset_source T μ h i), ?_⟩
 rw [mem_preimage, mem_closedBall_zero_iff, normalCoord_chart T (closedProduct_subset_source T μ h i), norm_complexCoords]; exact mem_closedBall_zero_iff.mp i.2

variable {T U t} {A : Region S} (H : AdaptedCharts.AdaptedAt S (A := A) (U.path T) t)

def definingMap : DefiningMap where
 domain := H.embedding ⁻¹' T.chart.target
 toFun := normalCoord T ∘ H.embedding
 isOpen_domain := T.chart.open_target.preimage H.smooth_embedding.continuous
 smoothAt x p := ((smoothAt_normalCoord T p).comp x (H.smooth_embedding x)).contDiffAt
 radius := 3/4
 radius_pos:=by norm_num
 isClosed_tube := (isClosed_sublevel T (μ := 3/4) (by norm_num)).preimage H.smooth_embedding.continuous

open SectorGluing
variable (R : ℝ) (w : R < 1) (e : OppositeFramings.outRadius < R) (T)

private lemma mem_link (z : OpenSolidTorus) :
    z ∈ (PhasedBoundaryLink.cores e).link.support ↔ ∃ p, z.2 = (parallelPoint p).val :=
  (PhasedBoundaryLink.pair_mem z).trans (exists_congr (fun _ => Iff.rfl))

lemma support_parallel :
    ((PhasedBoundaryLink.cores e).torusSheet T).support = ⋃ i : Bool,
      range (T.sliceMap (parallelPoint i)) := by
 let D := PhasedBoundaryLink.cores e; let Y := D.torusSheet T; ext x; constructor
 · intro g; obtain ⟨⟨x, s⟩, ⟨k, v⟩, rfl⟩ := g; obtain ⟨y, u⟩ := s
   obtain ⟨p, q⟩ :=
     (mem_link R e (y, u)).1 (show (y, u) ∈ (PhasedBoundaryLink.cores e).link.support from v)
   exact mem_iUnion.mpr ⟨p, (x, y), congrArg (fun u : Euclidean 2 => T.chart ((x, y), u))
       (show u = (parallelPoint p).val from q).symm⟩
 intro h; obtain ⟨i, z, rfl⟩ := mem_iUnion.mp h; rcases z with ⟨x, y⟩; refine ⟨ (x, y, (parallelPoint i).val), ⟨?_, ?_⟩, rfl⟩
 · exact (Arc.standard_source T).mpr (T.mem_source (parallelPoint i) (x, y))
 exact (mem_link R e _).2 ⟨i, rfl⟩

variable (U)

abbrev pairedFilling :=
  close T w (PhasedBoundaryLink.cores e) U (identityFilling T w (PhasedBoundaryLink.cores e)
      U.complement) (identityFilling T w (PhasedBoundaryLink.cores e) U)
-- a shape and a degree.
lemma slots_pairedFilling : (pairedFilling T U R w e).slots=[] := by
  rw [pairedFilling, slots_close, identity_slots, identity_slots, List.nil_append]

lemma sheet_pairedFilling :
    (pairedFilling T U R w e).sheet = (PhasedBoundaryLink.cores e).torusSheet T := by
 apply FramedSubmanifold.ext_frame; funext x; let r := PhasedBoundaryLink.cores e
 let K := U.completes_complement.phasedGluing T w r r
 let Q := K.glueFilling (identityFilling T w r _) (identityFilling T w r _)
 let R' := r.torusSheet T
 by_cases v : x ∈ closedRegion T R; swap
 · have p := Tube.Filling.extendByEmpty_off Q (mt (fun x => openRegion_subset T R x) v)
   have h : x ∉ ((PhasedBoundaryLink.cores e).torusSheet T).support := by
     rw [support_parallel T R e]; intro q; obtain ⟨i, a, h⟩ := mem_iUnion.mp q
     apply v; refine ⟨(a, (parallelPoint i).val), ⟨trivial, ?_⟩, h⟩; rw [mem_closedBall_zero_iff, parallelPoint_norm]; exact (show 1/2 < R from lt_trans (by norm_num [OppositeFramings.outRadius]) e).le
   exact p.self_of_nhds.trans (((PhasedBoundaryLink.cores e).torusSheet T).frame_zero_off_support _
       h).symm
 change (Tube.Filling.extendByEmpty Q).frame x = _; rw [(Tube.Filling.extendByEmpty_on Q v).self_of_nhds]
 rcases (K.cover ▸ v : x∈ (U.complement.phasedSector T w r r).carrier ∪ (U.phasedSector T w r r).carrier) with v|v; exacts [(K.glueFilling_left _ _ x v).self_of_nhds,(K.glueFilling_right _ _ x v).self_of_nhds]

end ParallelTori

end

end OAI.Geometry.Skein.TubePlacement

namespace OAI.Geometry.Skein.TubePlacement

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix
open Skein SeparatingCut
open DiskReading CoreLoop CoreLoop.ClosedEvaluation ExoticSphere.ParallelCore Sector Sector.Region
  Sector.Meridian
open scoped Sector.Meridian Sector.Meridian.Arc
noncomputable section

open CircleCoordinates CircleCoordinates.ComplexCoordinates Real Metric
open TubeSlices TubeSlices.SmallWidth TubeSlices.DefiningMap TubeSlices.ChartRadius
variable {S : Ambient} {T : FramedTube S.X} {t : ℝ} {U : Meridian.Arc}
variable {ε : ℝ} {W : DefiningMap} {y : ℂ} {Q r : ℝ}
namespace ParallelTori
open OAI.Geometry.Skein.NestedTubes.FiberContraction (Scale factor dilate contract isotopy)

abbrev affineFiber (y : ℂ) (r : ℝ) (x : TorusTube) : TorusTube :=
  (x.1, complexCoords.symm y + r • x.2)

structure FiberMotion (T : FramedTube S.X) (y : ℂ) (r Q : ℝ) where
  move : PositiveDiffeomorph S
  isotopicToId : move.IsotopicIn univ
  mem_source (x : TorusTube)(u : x ∈ closedProduct Q) : affineFiber y r x ∈ T.chart.source
  chart_germ (x : TorusTube)(u : x ∈ closedProduct Q) : move.f ∘ T.chart=ᶠ[𝓝 x] T.chart ∘ affineFiber y r

namespace FiberMotion

variable (p : FiberMotion T y r Q)
section
variable (R : ℝ) (w : R < 1) (e : OppositeFramings.outRadius < R)

lemma core_mem_disk (s : Bool) (h : (1 : ℝ)/2 ≤ Q) (x : Torus) :
    (x, (parallelPoint s).val) ∈ closedProduct Q :=
  ⟨trivial, mem_closedBall_zero_iff.mpr (parallelPoint_norm s ▸ h)⟩

lemma map_core {s : Bool} (h : (1 : ℝ)/2 ≤ Q) (x : Torus) :
    p.move.f (T.sliceMap (parallelPoint s) x) = T.chart (x, complexCoords.symm
        (levelValue y r s)) := by
 let z : TorusTube := (x, (parallelPoint s).val); let a := p.chart_germ z (core_mem_disk s h x)
 have l : complexCoords (affineFiber y r z).2= levelValue y r s:=by rw [affineFiber,map_add,complexCoords.apply_symm_apply,map_smul,complexCoords_core]; rfl
 exact a.self_of_nhds.trans (congrArg T.chart (Prod.ext rfl (complexCoords.injective
         (l.trans (complexCoords.apply_symm_apply _).symm))))

include p in
lemma translated_mem_source {s : Bool} (h : (1 : ℝ)/2 ≤ Q) (x : Torus) :
    (x, complexCoords.symm (levelValue y r s)) ∈ T.chart.source := by
 rw [show (x, complexCoords.symm (levelValue ..)) = affineFiber y r (x, (parallelPoint s).val) from Prod.ext rfl ?_]; exact p.mem_source _ (core_mem_disk s h x)
 rw [affineFiber]; dsimp only; unfold levelValue; rw [map_add, map_smul, ←complexCoords_core, complexCoords.symm_apply_apply]

variable (U)

include p in
lemma isotopy_interior : p.move.IsotopicIn (fullSlice S).piece.freeRegion :=
  full_free.symm ▸ p.isotopicToId

abbrev movedPair := (pairedFilling T U R w e).push p.move p.isotopy_interior.within

include p in
lemma support_movedPair (h : 1/2 ≤ Q) :
    (movedPair (U := U) p R w e).sheet.support=⋃ s : Bool, levelTorus T (levelValue y r s) := by
 rw [show (movedPair (U := U) p ..).sheet.support = p.move.f '' (pairedFilling T U R w e).sheet.support from FramedSubmanifold.pushforward_diff_support _ _, sheet_pairedFilling, support_parallel, image_iUnion]; apply congrArg iUnion; funext s
 rw [← range_comp]; ext x
 constructor
 · rintro ⟨z, rfl⟩; rw [Function.comp_apply, p.map_core h z]; exact (ParallelTori.mem_levelTorus T _ (p.translated_mem_source h z) (levelValue y r s)).mpr (complexCoords.apply_symm_apply _).symm
 intro g; obtain ⟨z, i, rfl⟩ := T.chart.toPartialEquiv.surjOn g.1; use z.1; rw [Function.comp_apply, p.map_core h z.1]; apply congrArg T.chart; exact Prod.ext rfl (complexCoords.injective ((complexCoords.apply_symm_apply _).trans ((ParallelTori.mem_levelTorus T z i _).mp g)))

end

open AdaptedCharts
variable {H : AdaptedAt S (A := (fullSlice S).piece) (U.path T) t} {m d : ℝ}

lemma annuliAndDisks (Z : Meridian.Arc) (q : ScaledChart H (ParallelTori.definingMap H) ε d r y m)
    (u : 2 ≤ m) (R : ℝ) (w : R < 1) (e : OppositeFramings.outRadius < R) (h : 1/2 ≤ Q) :
 AnnuliAndDisks q.layout (RimStraightening.pullback q.adaptedChart
     (p.movedPair (U := Z) R w e)) := by
 apply q.annuliAndDisks _ u; intro x; rw [p.support_movedPair _ _ _ _ h, mem_iUnion, mem_iUnion]; exact exists_congr (fun _ => Iff.rfl)

lemma map_sectorPoint (_q : ScaledChart H (ParallelTori.definingMap H) ε d r y m) (u : ChartCoords)
    (v : ‖u.2‖ ≤ Q) (x : Circle) :
 p.move.f (U.path T (t+r*u.1, x, complexCoords.symm u.2)) = U.path T
   (ScaledChart.sectorPoint t r y u x) := by
 let a := Circle.exp (t+r*u.1); let Y : TorusTube := ((a, x), complexCoords.symm u.2)
 have i : Y ∈ closedProduct Q := ⟨trivial, mem_closedBall_zero_iff.mpr (by rw [← norm_complexCoords, complexCoords.apply_symm_apply]; exact v)⟩
 have u := (p.chart_germ Y i).self_of_nhds; refine u.trans (congrArg T.chart (Prod.ext rfl ?_))
 change complexCoords.symm y+r • complexCoords.symm _ = complexCoords.symm (y+_); rw [map_add, map_smul]

end FiberMotion

end ParallelTori

end

end OAI.Geometry.Skein.TubePlacement

namespace OAI.Geometry.Skein.TubePlacement

open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold
open scoped _root_.Topology _root_.Manifold ContDiff Function Matrix
open Skein SeparatingCut
open DiskReading CoreLoop CoreLoop.ClosedEvaluation ExoticSphere.ParallelCore Sector Sector.Region
  Sector.Meridian
open scoped Sector.Meridian Sector.Meridian.Arc
noncomputable section

open CircleCoordinates CircleCoordinates.ComplexCoordinates Real Metric
open TubeSlices TubeSlices.SmallWidth TubeSlices.DefiningMap TubeSlices.ChartRadius ParallelTori
  SectorGluing
variable {S : Ambient} {T : FramedTube S.X} {U : Meridian.Arc} {t : ℝ}
variable {ε α r R d Q : ℝ} {y : ℂ}
namespace ComplementaryArc

abbrev interval (t r α : ℝ) := Icc (t-r*α) (t+r*α)

abbrev band (T : FramedTube S.X) (U : Meridian.Arc) (R t r α : ℝ) :=
  meridionalBand T R U (t-r*α) (t+r*α)

lemma half_le_radius {R : ℝ} (e : OppositeFramings.outRadius < R) : 1/2 ≤ R :=
  le_of_lt (lt_trans (by norm_num [OppositeFramings.outRadius]) e)

set_option maxHeartbeats 800000 in
structure Placement (T : FramedTube S.X) (U : Meridian.Arc) (R : ℝ) (w : R < 1)
    (e : OppositeFramings.outRadius < R) (α t : ℝ) where
 adaptedAt : AdaptedCharts.AdaptedAt S (A := (fullSlice S).piece) (U.complement.path T) t
 collarWidth : ℝ
 scale : ℝ
 radius : ℝ
 motionRadius : ℝ
 offset : ℂ
 scaledChart : AdaptedCharts.ScaledChart adaptedAt (definingMap adaptedAt) collarWidth scale radius offset 2
 fiberMotion : FiberMotion T offset radius motionRadius
 le_motionRadius : R ≤ motionRadius
 halfWidth_pos : 0 < α
 interval_subset : interval t radius α ⊆ U.complement.interiorInterval
 band_subset : fiberMotion.move.f '' band T U.complement R t radius α ⊆ (scaledChart.adaptedChart.ball 0).inside
 straightening : RimStraightening.Straightening scaledChart.adaptedChart (fiberMotion.movedPair (U := U) R w e) scaledChart.layout
     (fiberMotion.annuliAndDisks U scaledChart le_rfl R w e ((ComplementaryArc.half_le_radius e).trans le_motionRadius)) 1

end ComplementaryArc

end

end OAI.Geometry.Skein.TubePlacement
