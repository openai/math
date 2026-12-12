import OAI.Geometry.ExoticSphere.InsetFramings
import OAI.Geometry.Skein.CollarGraph

/-!
The six pants seams and two cable seams identify the legs incident to each corridor end. An integral
shear corrects the twist in the marked boundary coordinates.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section
open scoped ContDiff _root_.Manifold _root_.Topology Function
open Set Function Metric Filter TopologicalSpace _root_.Topology _root_.Manifold Matrix
open OAI.Algebra.BigradedComplex
open ExoticSphere Manifold.Gluing Manifold.TorusGluing _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.AttachingRegions
  Manifold.Surface
  CapGluing ExoticSphere Lattice.CableFilling
open Skein Cap
open Bars Bars.Pairing Bars.Attachment
open BoundaryFraming BoundaryFraming.BoundaryCycles BoundaryFraming.CycleSlots
open Sum (inl inr)

namespace SlotFraming
open OAI.Geometry.ExoticSphere.Incidence hiding Slot Match Cap

open OAI.Geometry.ExoticSphere.WesternCollar hiding westernPiece
open OAI.Geometry.ExoticSphere.SlotChart hiding collarDepth

abbrev Incidence.Corridor := Index

def Incidence.corridorEquivSlot : Incidence.Corridor ≃ Incidence.Slot where
  toFun := ![0, 4, 5, 1, 6, 9, 3, 7, 10, 8, 2]
  invFun := ![0, 3, 10, 6, 1, 2, 4, 7, 9, 5, 8]
  left_inv := by unfold LeftInverse; decide
  right_inv := by unfold RightInverse LeftInverse; decide

open SlotChart.End

abbrev Incidence.PantsIndex := Fin 6

abbrev Incidence.CableIndex := Fin 2

abbrev Incidence.SeamIndex := Incidence.PantsIndex ⊕ Incidence.CableIndex

def Incidence.valence : Incidence.SeamIndex→ℕ := Sum.elim (fun _ => 3) (fun _ => 2)

abbrev Incidence.Leg (i : Incidence.SeamIndex) := Fin (Incidence.valence i)

abbrev Incidence.CorridorEnd := Incidence.Corridor × End

def Incidence.endOfLeg : (i : Incidence.SeamIndex)→ Incidence.Leg i → Incidence.CorridorEnd
| inl i => (![![(0,End.source),(3,End.source),(6,End.source)],![(4,End.source),(7,End.source),(1,End.source)],![(5,End.source),(8,End.source),(2,End.source)],
             ![(0, End.target), (1, End.target), (2, End.target)], ![(4, End.target), (5, End.target), (9, End.target)], ![(6, End.target), (8, End.target), (10, End.target)]] : Fin 6→ Fin 3 → Incidence.CorridorEnd) i
| inr i => (![![(3,End.target),(9,End.source)],![(7,End.target),(10,End.source)]] : Fin 2 → Fin 2 → Incidence.CorridorEnd) i

def Incidence.flagOfLeg : (i : Incidence.SeamIndex) → Incidence.Leg i → AttachingRegions.Port
| inl i => (![port0,port1,port2,port3,port4,port5]:Fin 6→Fin 3→AttachingRegions.Port) i
| inr i => (![port6,port7]:Fin 2→Fin 2→AttachingRegions.Port) i

lemma Incidence.bijective_endOfLeg :
    Bijective (fun z:Σ i, Incidence.Leg i => Incidence.endOfLeg z.fst z.snd) := by
  constructor; swap; unfold Surjective; decide
  rintro ⟨i, j⟩ ⟨w, p⟩ h
  exact (show ∀ i j w p, Incidence.endOfLeg i j = Incidence.endOfLeg w p→ Sigma.mk
      (β := fun i => Incidence.Leg i) i j = ⟨w, p⟩ from by decide) i j w p h

abbrev Incidence.incidence := Equiv.ofBijective _ Incidence.bijective_endOfLeg

def Incidence.seamOfEnd : Incidence.Corridor → End → Seam := fun k s =>
    let u := ends (Incidence.corridorEquivSlot k)
    if k < 9 then if s = End.source then u.1 else u.2 else if s = End.source then u.2 else u.1

def Incidence.legOfEnd {k : Incidence.Corridor} (s : End) := Incidence.incidence.symm (k, s)

lemma Incidence.markedCorridor_incidence :
    Incidence.legOfEnd End.source (k := 8) = ⟨(inl 2 : Incidence.SeamIndex), (1 : Fin 3)⟩ ∧
      Incidence.legOfEnd End.target (k := 8) = ⟨(inl 5 : Incidence.SeamIndex), (1 : Fin 3)⟩ ∧
      Incidence.seamOfEnd 8 End.source = 2 ∧ Incidence.seamOfEnd 8 End.target = 5 :=
  ⟨Incidence.incidence.symm_apply_eq.mpr (show (8, End.source) = _ from rfl),
      Incidence.incidence.symm_apply_eq.mpr (show (8, End.target) = _ from rfl), by decide⟩

namespace SeamModels
open Lattice.CircleProduct
variable {X Y' Z : Type} [TopologicalSpace X] [TopologicalSpace Y'] [TopologicalSpace Z]
  {R T Q : OpenManifold 2}

structure CollaredEmbedding (B : CollaredManifold X R) (C : CollaredManifold Y' T) where
  toFun : X → Y'
  isClosedEmbedding : IsClosedEmbedding toFun
  boundaryMap : R.X → T.X
  map_collar (x t) : toFun (B.collar.map (x, t)) = C.collar.map (boundaryMap x, t)
  interiorMap : B.inner.domain.X → C.inner.domain.X
  isLocalDiffeomorph : B.inner.domain.atlas.LocalDiffeo C.inner.domain.atlas interiorMap
  map_interior (x) : toFun (B.inner.f x) = C.inner.f (interiorMap x)

namespace CollaredEmbedding
variable (B : CollaredManifold X R) (C : CollaredManifold Y' T)

def left : CollaredEmbedding B (B.sum C) :=
  ⟨Sum.inl, IsClosedEmbedding.inl, Sum.inl, fun _ _ => rfl, Sum.inl,
      SmoothStructure.localDiffeo_inl B.inner.domain.atlas C.inner.domain.atlas, fun _ => rfl⟩

def right : CollaredEmbedding C (B.sum C) :=
  ⟨Sum.inr, IsClosedEmbedding.inr, Sum.inr, fun _ _ => rfl, Sum.inr,
      SmoothStructure.localDiffeo_inr B.inner.domain.atlas C.inner.domain.atlas, fun _ => rfl⟩

variable {B C}

def trans {A : CollaredManifold Z Q} (i : CollaredEmbedding B C) (j : CollaredEmbedding C A) :
    CollaredEmbedding B A where
  toFun := j.toFun ∘ i.toFun
  isClosedEmbedding := j.isClosedEmbedding.comp i.isClosedEmbedding
  boundaryMap := j.boundaryMap ∘ i.boundaryMap
  map_collar x t := (congrArg _ (i.map_collar x t)).trans (j.map_collar _ t)
  interiorMap := j.interiorMap ∘ i.interiorMap
  isLocalDiffeomorph := SmoothStructure.LocalDiffeo.comp i.isLocalDiffeomorph j.isLocalDiffeomorph
  map_interior x := (congrArg j.toFun (i.map_interior x)).trans (j.map_interior _)

end CollaredEmbedding

open CollaredEmbedding
open Lattice.AttachingRegions

abbrev includeRegion0 :=
  (left FourthHoleFilling.filledBody region3).trans (left pair03 (pair12.sum (pair45.sum pair67)))

abbrev includeRegion3 :=
  (right FourthHoleFilling.filledBody region3).trans (left pair03 (pair12.sum (pair45.sum pair67)))

abbrev includeOtherSeams := right pair03 (pair12.sum (pair45.sum pair67))

abbrev includePair12 := (left pair12 (pair45.sum pair67)).trans includeOtherSeams

abbrev includeRegion1 :=
  (left FaceDecomposition.baseProduct FaceDecomposition.baseProduct).trans includePair12

abbrev includeRegion2 :=
  (right FaceDecomposition.baseProduct FaceDecomposition.baseProduct).trans includePair12

abbrev includeOuterSeams := (right pair12 (pair45.sum pair67)).trans includeOtherSeams

abbrev includePair45 := (left pair45 pair67).trans includeOuterSeams

abbrev includeRegion4 := (left region4 region5).trans includePair45

abbrev includeRegion5 := (right region4 region5).trans includePair45

abbrev includePair67 := (right pair45 pair67).trans includeOuterSeams

abbrev includeRegion6 := (left region6 region7).trans includePair67

abbrev includeRegion7 := (right region6 region7).trans includePair67

structure PantsModel where
  punctures : DiskFamily RiemannSphere.smoothStructure (Fin 3)
  twists : Fin 3 → ℤ

abbrev marking (a : PantsModel) := shearCharts a.twists

structure PantsSeam (i : Incidence.PantsIndex) extends PantsModel where
  inclusion : CollaredEmbedding (CircleProduct.body punctures) AttachingRegions.body
  map_leg (j : Incidence.Leg (inl i)) (z : Manifold.TorusModel.Torus) : inclusion.boundaryMap ((shearCharts twists).chart j z) = AttachingRegions.charts.chart (Incidence.flagOfLeg (inl i) j) z

def pantsSeam : (i : Incidence.PantsIndex) → PantsSeam i
| 0 => ⟨⟨FourthHoleFilling.pants,height0⟩,includeRegion0,fun _ _=>rfl⟩
| 1 => ⟨⟨Pants.pants,height1⟩,includeRegion1,fun _ _=>rfl⟩
| 2 => ⟨⟨Pants.pants,height2⟩,includeRegion2,fun _ _=>rfl⟩
| 3 => ⟨⟨CuspA.pants,height3⟩,includeRegion3,fun _ _=>rfl⟩
| 4 => ⟨⟨CuspB.nodePants.pants,height4⟩,includeRegion4,fun _ _=>rfl⟩
| 5 => ⟨⟨CuspC.nodePants.pants,height5⟩,includeRegion5,fun _ _=>rfl⟩

open Lattice.SolidTorus

abbrev preFilling (a : PantsModel) := (CircleProduct.body a.punctures).sum solid

abbrev FillingGluing :=
  BoundaryPairing ((CircleProduct.boundary 3).sum smoothTorus) smoothTorus (tori (Fin 2))

structure CableSeam (c : Incidence.CableIndex) where
  pants : PantsModel
  gluing : FillingGluing
  turn : TorusMatrix
  freeLeg : Fin 2 → Fin 3
  filledLeg : Fin 3
  bijective_legs : Bijective (Sum.elim freeLeg (fun _ : Unit => filledLeg))

  pantsFirst : Bool
  pants_attachment (z : Manifold.TorusModel.Torus) : (if pantsFirst then gluing.left z else gluing.right z) = Sum.inl ((marking pants).chart filledLeg (turn.act z))
  solid_attachment (z : Manifold.TorusModel.Torus) : (if pantsFirst then gluing.right z else gluing.left z) = Sum.inr z
  free_marking (i z) : gluing.free (i, z) = Sum.inl ((marking pants).chart (freeLeg i) z)
  inclusion : CollaredEmbedding (gluing.quotientManifold (preFilling pants)) AttachingRegions.body
  map_leg (i) (z : Manifold.TorusModel.Torus) : inclusion.boundaryMap (i, z) = AttachingRegions.charts.chart (Incidence.flagOfLeg (inr c) i) z

private def fillingTurn (P : PantsModel) (u : TorusMatrix) (i : Fin 3) : TorusMatrix :=
  ((TorusMatrix.shear (P.twists i))⁻¹*u)

private lemma turn_mul_inv_apply {u v : TorusMatrix} (z : Manifold.TorusModel.Torus) :
    u.act ((u⁻¹*v).act z) = v.act z := by
  rw [TorusMatrix.mul_act u⁻¹ v z, u.act_inv]

private lemma marking_apply (p : PantsModel) (i : Fin 3) (u : Manifold.TorusModel.Torus) :
    (marking p).chart i u = (parametrization 3).chart i ((TorusMatrix.shear (p.twists i)).act u) :=
      rfl

abbrev firstCablePants : PantsModel := ⟨CuspB.cableProfile.pants, height6⟩

abbrev secondCablePants : PantsModel := ⟨CuspC.innerPants, height7⟩

def firstCableSeam : CableSeam 0 where
  pants := firstCablePants
  gluing := seam6
  turn := fillingTurn firstCablePants CuspB.coneMatrix 1
  freeLeg := freeIndex6
  filledLeg := 1
  bijective_legs := ⟨by unfold Injective; decide, by unfold Surjective; decide⟩
  pantsFirst := false
  pants_attachment z := by
    have w : seam6.right z = Sum.inl ((parametrization 3).chart 1 (CuspB.coneMatrix.act z)) :=
      realizes_seam6.dest.map_chart () z
    change seam6.right z = _; rw [w, marking_apply]; exact congrArg (fun a => Sum.inl ((parametrization 3).chart 1 a)) (turn_mul_inv_apply z).symm
  solid_attachment z := (realizes_seam6.src.map_chart () z).trans (congrArg Sum.inr (TorusMatrix.one_act z))
  free_marking i z := realizes_seam6.free.map_chart i z
  inclusion := includeRegion6
  map_leg i z := rfl

def secondCableSeam : CableSeam 1 where
  pants := secondCablePants
  gluing := seam7
  turn := fillingTurn secondCablePants slope7 0
  freeLeg := freeIndex7
  filledLeg := 0
  bijective_legs := ⟨by unfold Injective; decide, by unfold Surjective; decide⟩
  pantsFirst := true
  pants_attachment z := by
    have w : seam7.left z = Sum.inl ((parametrization 3).chart 0 (slope7.act z)) :=
      realizes_seam7.src.map_chart () z
    change seam7.left z = _; rw [w, marking_apply]; exact congrArg (fun a => Sum.inl ((parametrization 3).chart 0 a)) (turn_mul_inv_apply z).symm
  solid_attachment z := (realizes_seam7.dest.map_chart () z).trans (congrArg Sum.inr (TorusMatrix.one_act z))
  free_marking i z := realizes_seam7.free.map_chart i z
  inclusion := includeRegion7
  map_leg i z := rfl

def cableSeam : (c : Incidence.CableIndex) → CableSeam c
| 0 => firstCableSeam
| 1 => secondCableSeam

end SeamModels
end SlotFraming

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
open scoped ContDiff _root_.Manifold _root_.Topology Function RealInnerProductSpace
open Set Function Filter _root_.Topology TopologicalSpace _root_.Manifold Matrix
  Manifold.PartialDiffeomorph
open ExoticSphere Manifold.Gluing Manifold.TorusGluing _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.AttachingRegions
  Manifold.Surface
  CapGluing ExoticSphere
open Skein Cap
open Sum (inl inr)

open OAI.Geometry.ExoticSphere.WesternCollar hiding westernPiece

namespace SlotFraming.Collar
open Incidence SeamModels
open OAI.Geometry.ExoticSphere.SlotChart hiding emptyPiece

namespace Height
open Manifold.SupportedIsotopy

scoped instance prodChartedSpace : ChartedSpace (ℝ × Skein.Euclidean 3) (ℝ × Boundary) := _root_.prodChartedSpace ..

def rescale (t : ℝ) := 5/64*t

end Height

namespace Compression

private abbrev scale : ℝ := 5/24

private def denominator (t : ℝ) := Real.sqrt (scale^2+t^2)

def compress (t : ℝ) := 13/8*t/denominator t

end Compression

open Height
namespace Ends

open Compression (compress)
open Manifold.SupportedIsotopy

scoped instance : ChartedSpace (TorusModel × ℝ) (Torus × ℝ) := _root_.prodChartedSpace ..

open SlotChart.End

def wall (s : Bool) := if s then End.target else End.source

def seam (k : Incidence.Corridor) (s : Bool) : SeamIndex := (legOfEnd (k := k) (wall s)).fst

end Ends
end SlotFraming.Collar

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section
open scoped ContDiff _root_.Manifold _root_.Topology Function
open Set Function Filter _root_.Topology TopologicalSpace _root_.Manifold Matrix
  Manifold.PartialDiffeomorph
open ExoticSphere Manifold.Gluing Manifold.TorusGluing _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.AttachingRegions
  Manifold.Surface
  CapGluing ExoticSphere
open Skein Cap
open Sum (inl inr)
open WesternCollar
open ParallelCore Skein.Sector

namespace SlotFraming.Collar
open Incidence SeamModels
open OAI.Geometry.ExoticSphere.SlotChart hiding emptyPiece
open Manifold.SupportedIsotopy
open Skein.ThomCollapse.CollarGraph hiding alternateLift
open scoped Height Ends
open Height
open Ends hiding seam

namespace BareSurface

open Skein.Isotopy Skein.Isotopy.ParallelTori

open SlotChart.Framing

open Skein.SeparatingCut hiding Band
open SlotChart.End

open Skein.Sector
open Skein.Sector.Region
variable {H : BallOperations} (o : Manifold.ChartOrientation AmbientSpace CappedManifold)
  (d : Reparametrization.PreservesIdentity H)

variable {V : Ambient}

def toFilling {P : Region V} (A : ThomCollapse.CompactSurface V.X) (p : P.TrivialBoundary)
    (u : A.support ⊆ P.freeRegion) :
    Region.Filling P where
  slots := []
  sheet := A.sheet
  apart := .nil
  bodies := by simp
  matchSlots := by simp
  bound := by rw [holes_nil,sdiff_empty, inter_eq_left.mpr (u.trans P.freeRegion_subset)]; exact A.compact
  collar x y := EventuallyEq.trans (by
    filter_upwards [A.compact.isClosed.isOpen_compl.mem_nhds (show x ∉ A.support from fun h => y.2 (u h))] with z l using A.sheet.frame_zero_off_support z l) (p.frame x y).symm

end BareSurface
end SlotFraming.Collar

end

end OAI.Geometry.ExoticSphere

/-! ## Data for the seam product & slot product -/

namespace OAI.Geometry.ExoticSphere

noncomputable section
open scoped ContDiff _root_.Manifold _root_.Topology Function
open Set Filter Function _root_.Topology TopologicalSpace _root_.Manifold Matrix
  Manifold.PartialDiffeomorph
open ExoticSphere Manifold.Gluing Manifold.TorusGluing _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.AttachingRegions
  Manifold.Surface CapGluing
open Skein Cap
open Sum (inl inr)
open WesternCollar
open ParallelCore Skein.Sector

namespace SlotFraming.Collar
open Incidence SeamModels
open Manifold.SupportedIsotopy
open Skein.ThomCollapse.CollarGraph hiding alternateLift
open OAI.Geometry.ExoticSphere.SlotChart hiding emptyPiece
open scoped Height Ends
open Height Ends BareSurface Skein.Sector.Region

def projection (x : CappedManifold) := (collar.symm x).2

abbrev DisjointProjections (x y : ThomCollapse.CompactSurface CappedManifold) :=
  Disjoint (projection '' x.support) (projection '' y.support)

lemma DisjointProjections.disjoint {A B} (s : DisjointProjections A B) :
    Disjoint A.support B.support :=
  Set.disjoint_left.mpr fun _ h i => Set.disjoint_left.mp s (mem_image_of_mem _ h)
    (mem_image_of_mem _ i)

end SlotFraming.Collar

end

end OAI.Geometry.ExoticSphere

/-! ## Section not the mark, connections at the cone fill -/

namespace OAI.Geometry.ExoticSphere

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Set Filter Function _root_.Topology TopologicalSpace _root_.Manifold
  Manifold.PartialDiffeomorph
open ExoticSphere Manifold.Gluing Manifold.TorusGluing _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.AttachingRegions
  Manifold.Surface
  CapGluing ExoticSphere
open Skein Cap
open Sum (inl inr)
open ParallelCore Skein.Sector

noncomputable section
namespace SlotFraming.Shear
open Incidence SeamModels
open Collar Collar.Ends Collar.BareSurface
open WesternCollar
open SlotChart
open SlotChart.Framing
open SlotChart.End

abbrev model (i : SeamIndex) : PantsModel :=
  Sum.elim (fun i => (pantsSeam i).toPantsModel) (fun c => (cableSeam c).pants) i

def boundaryIndex : (i : SeamIndex) → Leg i → Fin 3
| inl _ => id
| inr c => (cableSeam c).freeLeg

abbrev seamEnd (u : Incidence.Corridor × End) : (Σ i : SeamIndex, Leg i) := legOfEnd (k := u.1) u.2

def twistNumber (k : Incidence.Corridor) (b : End) : ℤ := let u := seamEnd (k, b); (model u.1).twists (boundaryIndex u.fst u.snd)

lemma twistNumber_markedCorridor : twistNumber 8 .target = 0 ∧ twistNumber 8 .source = 0 := by
  refine ⟨?_, ?_⟩ <;> simp only [twistNumber, seamEnd]; rw [Incidence.markedCorridor_incidence.2.1]; rfl; rw [markedCorridor_incidence.1]; rfl

def inverseShear (k : ℤ) : TorusMatrix := ⟨1, 0, -k, 1, by simp⟩

open PunctureHolonomy.CircleProduct

-- Cast chart witness and physical coordinates.
section
variable {X : Type} [TopologicalSpace X] [ChartedSpace AmbientSpace X]

def reparametrize (T : FramedTube X) (u : TorusMatrix) : FramedTube X := by
  let g := tubeDiffeomorph 0 (ContinuousLinearEquiv.refl ℝ _) u
  refine ⟨g.toPartialDiffeomorph.trans T.chart, fun p t => ⟨trivial, T.source_contains
        ⟨trivial, ?_⟩⟩⟩
  change 0+p.2 ∈ disk 2; simpa using t.2

@[simp] lemma reparametrize_chart (T : FramedTube X) (u : TorusMatrix) (z : TorusTube) :
    (reparametrize T u).chart z = T.chart ((u.act z.1), z.2) := by
  change T.chart (u.act z.1, (0 : Skein.Euclidean 2)+z.2) = _; rw [zero_add]

open Skein.Isotopy.ParallelTori

lemma reparametrize_sheet (T : FramedTube X) (u : TorusMatrix) (i : Bool) :
    (track (reparametrize T u) i).sheet = (track T i).sheet := by
   refine sameSheet (torusDiffeomorph u) ((torusDiffeomorph u).toEquiv.surjective) id rfl
     (contDiff_id.contDiffAt) ?_ (fun z => reparametrize_chart T u _) ?_
   · intro z; filter_upwards [continuousAt_snd (p := (z, (SeparatingCut.parallelPoint i).val)) |>.eventually ((Metric.isOpen_ball).mem_nhds (SeparatingCut.parallelPoint i).prop)] with p v using (congrArg T.chart.symm (reparametrize_chart T u p)).trans (T.chart.symm_apply_apply (T.source_contains ⟨trivial, v⟩))
   rw [fderiv_id]; rfl

end

section
open Skein.Sector.Region
variable {U : SeparatingCut.Ambient} (T : FramedTube U.X) (u : TorusMatrix)

lemma image_reparametrize (s : Set (Skein.Euclidean 2)) :
    (reparametrize T u).chart '' (univ ×ˢ s) = T.chart '' (univ ×ˢ s) := by
  ext; constructor
  · rintro ⟨p, m, rfl⟩; exact ⟨(u.act p.1, p.2), ⟨trivial, m.2⟩, (reparametrize_chart ..).symm⟩
  rintro ⟨⟨z, x⟩, m, rfl⟩; obtain ⟨z, rfl⟩ := u.diffeomorph.surjective z; exact ⟨(z, x), m, reparametrize_chart ..⟩

lemma region_reparametrize :
    AnnularTrace.Tube.region (W := U) (reparametrize T u) = AnnularTrace.Tube.region T :=
  image_reparametrize ..

lemma free_reparametrize :
    (AnnularTrace.Tube.zone (W := U) (reparametrize T u)).freeRegion =
      (AnnularTrace.Tube.zone (W := U) T).freeRegion :=
  image_reparametrize ..

end

abbrev correction (k b) := inverseShear (twistNumber k b)

abbrev tube (k : Incidence.Corridor) (b : End) := reparametrize (legTube k b) (correction k b)

lemma markedCorridor_target (z : Manifold.TorusModel.Torus) :
    (endAction 8 .target).act ((correction 8 .target).act (z.1, z.2⁻¹)) =
      InsetTube.PolarTransition.enter.act z := by
  rw [correction, twistNumber_markedCorridor.1, show inverseShear 0 = (1 : TorusMatrix) from rfl, TorusMatrix.one_act]; exact InsetTube.PolarTransition.endAction_inv ..

open Skein.Sector.Region Collar.BareSurface
variable {H : BallOperations} (o : Manifold.ChartOrientation AmbientSpace CappedManifold)
  (d : Reparametrization.PreservesIdentity H)
local notation "W•" => WesternCollar.cut o d
lemma region_subset_slot (k : Incidence.Corridor) (w : End) :
    AnnularTrace.Tube.region (W := W•) (Shear.tube k w) ⊆ (emptyPiece o d k).freeRegion :=
  (region_reparametrize (U := W•) ..).symm ▸ legRegion o d k w

end SlotFraming.Shear

end

end OAI.Geometry.ExoticSphere
