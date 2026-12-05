module

public import OAI.GeometricTopology.ModelTori.Shelling

namespace OAI

@[expose] public section

/-!
Three solid tori in square coordinates and meridian disks for the inner pair.
-/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace GeometricTopology.ModelTori

open CubicalShelling

-- convention: source always P or a subset; target plain ideal clocks
def openSquareSet : Set Plane := square.s \ squareBoundary.s

@[simp] lemma Pq_ball : square.s = closedUnitBall Plane := by
 ext x
 rw[mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
 simp only[Real.norm_eq_abs, abs_le]
 rfl

-- arithmetic simp
namespace Tiny
@[simp] lemma prod_s {X Y}[CubicalPartition X][CubicalPartition Y] (u : EncodedSet X) (v : EncodedSet Y) :
    (u ×ⁿ v).s = u.s ×ˢ v.s := rfl
@[simp] lemma minus_s {X}[CubicalPartition X] (u v : EncodedSet X) : (u\v).s = u.s\v.s := rfl
@[simp] lemma union_s {X}[CubicalPartition X] (u v : EncodedSet X) : (u ∪ v).s = u.s ∪ v.s := rfl
end Tiny

@[simp] lemma Sq_sphere : squareBoundary.s = unitSphereSet Plane := by
 have t := (segmentBall ⊠ᵒ segmentBall).R.eq squareBoundary (by decide +kernel)
 rw [← t]
 change ((segmentEnds.s ×ˢ Icc _ _) ∪ (Icc _ _ ×ˢ segmentEnds.s)) = sphere ((0, 0) : Plane) 1
 have e : segmentEnds.s = sphere 0 1 := by
    ext; simp[segmentEnds]; change (_ = -1 ∨ _ = 1) ↔ _; grind
 have p : Icc (-1 : ℝ) 1 = closedBall 0 1 := by ext; simp[abs_le]
 rw[e, p, sphere_prod]

@[simp] lemma rim_ball : openSquareSet = ball 0 1 := by
 unfold openSquareSet
 rw [Pq_ball, Sq_sphere]
 ext; simp [closedUnitBall, unitSphereSet]

def solidTorus : EncodedSet planePair := square ×ⁿ squareBoundary
def torusBoundary : EncodedSet planePair := squareBoundary ×ⁿ squareBoundary
def openSquare := square\squareBoundary
def tripleTorus : EncodedSet planeTriple := squareBoundary ×ⁿ squareBoundary ×ⁿ squareBoundary

-- fixed coordinating edges total functions
@[simp] def leftParam (s : ℝ) : Plane := (-1, s)
@[simp] def rightParam (s : ℝ) : Plane := (1, s)
@[simp] def bottomParam (s : ℝ) : Plane := (s,-1)
@[simp] def topParam (s : ℝ) : Plane := (s, 1)

@[simp] def outerFaceMap (x : Plane) : planePair := (rightParam x.1, rightParam x.2)
@[simp] def firstFaceMap (y : Plane) : planePair := (leftParam y.2, bottomParam y.1)
@[simp] def secondFaceMap (y : Plane) : planePair := (leftParam y.2, topParam (-y.1))

lemma wb_eq : negativeEnd.s = {-1} := rfl
lemma wt_eq : positiveEnd.s = {1} := rfl
lemma wall_eq : unitSegment.s = Icc (-1) 1 := rfl

lemma outerFace_injective : Injective outerFaceMap := by rintro ⟨s, t⟩ ⟨r, u⟩; simp
lemma firstFace_injective : Injective firstFaceMap := by rintro ⟨s, t⟩ ⟨r, u⟩; simp [and_comm]
lemma secondFace_injective : Injective secondFaceMap := by rintro ⟨s, t⟩ ⟨r, u⟩; simp [and_comm]

/-- For filling meridians -/
lemma first_boundary_image : firstFaceMap '' squareBoundary.s = firstSeam.s := by
 unfold firstSeam
 ext ⟨⟨_, s⟩, ⟨v, r⟩⟩
 simp [mem_image, squareBoundary, leftEdge, rightEdge, bottomEdge, topEdge, leftVertices, bottomVertices, segmentEnds, wb_eq, wt_eq, wall_eq]
 grind

lemma second_boundary_image : secondFaceMap '' squareBoundary.s = secondSeam.s := by
 unfold secondSeam
 ext ⟨⟨_, s⟩, ⟨v, r⟩⟩
 simp [mem_image, squareBoundary, leftEdge, rightEdge, bottomEdge, topEdge, leftVertices, topVertices, segmentEnds, wb_eq, wt_eq, wall_eq]
 constructor; grind
 intro z; exact ⟨-v, by grind⟩

lemma outer_boundary_image : outerFaceMap '' squareBoundary.s = seam.s := by
 unfold seam
 ext ⟨⟨_, s⟩, ⟨v, r⟩⟩
 simp [mem_image, squareBoundary, leftEdge, rightEdge, bottomEdge, topEdge, rightVertices, segmentEnds, wb_eq, wt_eq, wall_eq]
 grind

lemma first_face_image : firstFaceMap '' square.s = (leftEdge ×ⁿ bottomEdge).s := by

 ext ⟨⟨_, s⟩, ⟨v, r⟩⟩
 simp [mem_image, square, leftEdge, bottomEdge, wb_eq, wall_eq]
 grind

lemma second_face_image : secondFaceMap '' square.s = (leftEdge ×ⁿ topEdge).s := by

 ext ⟨⟨_, s⟩, ⟨v, r⟩⟩
 simp [mem_image, square, leftEdge, topEdge, wb_eq, wt_eq, wall_eq]
 constructor; grind
 intro z; exact ⟨-v, by grind⟩

lemma outer_face_image : outerFaceMap '' square.s = (rightEdge ×ⁿ rightEdge).s := by

 ext ⟨⟨_, s⟩, ⟨v, r⟩⟩
 simp [mem_image, square, rightEdge, wt_eq, wall_eq]
 grind

def outerEmbedding (z : planePair) : planeTriple := (outerFaceMap z.1, z.2)
def firstEmbedding (z : planePair) : planeTriple :=
    ((z.1, (firstFaceMap z.2).1), (firstFaceMap z.2).2)
def secondEmbedding (z : planePair) : planeTriple :=
    (((secondFaceMap z.2).1, z.1), (secondFaceMap z.2).2)
lemma injective_firstEmbedding :
    Injective firstEmbedding := by rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩; simp [firstEmbedding]; tauto
lemma injective_secondEmbedding :
    Injective secondEmbedding := by rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩; simp [secondEmbedding]; tauto
lemma injective_outerEmbedding :
    Injective outerEmbedding := by rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩; simp [outerEmbedding]

@[fun_prop] lemma continuous_firstEmbedding : Continuous firstEmbedding := by unfold firstEmbedding firstFaceMap leftParam bottomParam; fun_prop
@[fun_prop] lemma continuous_secondEmbedding : Continuous secondEmbedding := by unfold secondEmbedding secondFaceMap leftParam topParam; fun_prop
@[fun_prop] lemma continuous_outerEmbedding : Continuous outerEmbedding := by unfold outerEmbedding outerFaceMap rightParam; fun_prop

def firstTube (U : EncodedSet Plane) := U ×ⁿ leftEdge ×ⁿ bottomEdge
def secondTube (U : EncodedSet Plane) := leftEdge ×ⁿ U ×ⁿ topEdge
def outerTube := rightEdge ×ⁿ rightEdge ×ⁿ squareBoundary
def outerTubeBoundary := seam ×ⁿ squareBoundary

def firstTubeBoundary (U) :=
    firstTube U \ (U ×ⁿ (leftEdge\leftVertices) ×ⁿ (bottomEdge\bottomVertices))
def secondTubeBoundary (U) := secondTube U \ ((leftEdge\leftVertices) ×ⁿ U ×ⁿ (topEdge\topVertices))

def firstFilling :=
  ((leftEdge ×ⁿ squareBoundary ×ⁿ squareBoundary \ (leftEdge ×ⁿ squareBoundary ×ⁿ (topEdge\topVertices))) \ (leftEdge ×ⁿ (leftEdge\leftVertices) ×ⁿ (bottomEdge\bottomVertices))
  ) ∪ leftEdge ×ⁿ square ×ⁿ topVertices

def secondFilling :=
  ((squareBoundary ×ⁿ leftEdge ×ⁿ squareBoundary \ (squareBoundary ×ⁿ leftEdge ×ⁿ (bottomEdge\bottomVertices))) \ ((leftEdge\leftVertices) ×ⁿ leftEdge ×ⁿ (topEdge\topVertices))) ∪ square ×ⁿ leftEdge ×ⁿ bottomVertices

lemma outerTubeBoundary_eq : outerEmbedding '' torusBoundary.s = outerTubeBoundary.s := by
 change Prod.map outerFaceMap id '' (squareBoundary.s ×ˢ squareBoundary.s) = seam.s ×ˢ squareBoundary.s
 rw[prodMap_image_prod, outer_boundary_image, image_id]

lemma outerTube_eq : outerEmbedding '' solidTorus.s = outerTube.s := by
 change Prod.map outerFaceMap id '' (square.s ×ˢ squareBoundary.s) = (rightEdge×ⁿrightEdge).s ×ˢ squareBoundary.s
 rw[prodMap_image_prod, outer_face_image, image_id]

lemma mem_first_product {U V : Set Plane} (z : planeTriple) :
  z ∈ firstEmbedding '' (U ×ˢ V) ↔ z.1.1 ∈ U ∧ (z.1.2, z.2) ∈ firstFaceMap '' V := by
  rcases z with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩
  simp [firstEmbedding, mem_image, and_assoc]
lemma mem_second_product {U V : Set Plane} (z : planeTriple) :
  z ∈ secondEmbedding '' (U ×ˢ V) ↔ z.1.2 ∈ U ∧ (z.1.1, z.2) ∈ secondFaceMap '' V := by
  rcases z with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩
  simp [secondEmbedding, mem_image, and_assoc, exists_and_left]

lemma firstTube_eq (U) : firstEmbedding '' (U.s ×ˢ square.s) = (firstTube U).s := by
 ext z; rw [mem_first_product, first_face_image]
 simp only [firstTube, Tiny.prod_s, mem_prod]
 tauto

lemma firstTubeBoundary_eq (U) : firstEmbedding '' (U.s ×ˢ squareBoundary.s) =
    (firstTubeBoundary U).s := by
 ext z; rw [mem_first_product, first_boundary_image]
 simp only [firstSeam, firstTubeBoundary, firstTube, Tiny.prod_s, Tiny.minus_s, mem_prod, Set.mem_sdiff]
 tauto

lemma mem_firstFilling (u v t : Plane) :
 ((u, v), t) ∈ firstFilling.s ↔ u ∈ leftEdge.s ∧ (v, t) ∈ firstCutSurface.s := by
 simp only [firstFilling, firstCutSurface, Tiny.prod_s, Tiny.minus_s, Tiny.union_s, mem_prod, mem_union, Set.mem_sdiff]
 tauto

lemma secondTube_eq (U) : secondEmbedding '' (U.s ×ˢ square.s) = (secondTube U).s := by
 ext z; rw [mem_second_product, second_face_image]
 simp only [secondTube, Tiny.prod_s, mem_prod]
 tauto

lemma secondTubeBoundary_eq (U) : secondEmbedding '' (U.s ×ˢ squareBoundary.s) =
    (secondTubeBoundary U).s := by
 ext z; rw [mem_second_product, second_boundary_image]
 simp only [secondSeam, secondTubeBoundary, secondTube, Tiny.prod_s, Tiny.minus_s, mem_prod, Set.mem_sdiff]
 tauto

lemma mem_secondFilling (u v t : Plane) :
 ((u, v), t) ∈ secondFilling.s ↔ v ∈ leftEdge.s ∧ (u, t) ∈ secondCutSurface.s := by
 simp only [secondFilling, secondCutSurface, Tiny.prod_s, Tiny.minus_s, Tiny.union_s, mem_prod, mem_union, Set.mem_sdiff]
 tauto

def Holes : EncodedSet planeTriple :=
    outerTube \ outerTubeBoundary ∪ (firstTube squareBoundary \ firstTubeBoundary squareBoundary) ∪ (secondTube squareBoundary \ secondTubeBoundary squareBoundary)
def Outside : EncodedSet planeTriple := tripleTorus \ Holes
def filledComplement : EncodedSet planeTriple :=
    Outside ∪ firstTubeBoundary square ∪ secondTubeBoundary square

lemma holes_eq :
   Holes.s =
    outerEmbedding '' (openSquareSet ×ˢ squareBoundary.s) ∪ firstEmbedding '' (squareBoundary.s ×ˢ openSquareSet) ∪ secondEmbedding '' (squareBoundary.s ×ˢ openSquareSet) := by
 have h : openSquareSet ×ˢ squareBoundary.s = solidTorus.s\torusBoundary.s := by
    ext; simp [openSquareSet, solidTorus, torusBoundary]; grind
 rw [h, image_sdiff injective_outerEmbedding, outerTubeBoundary_eq, outerTube_eq]
 have k : squareBoundary.s ×ˢ openSquareSet = squareBoundary.s ×ˢ square.s\(squareBoundary.s ×ˢ squareBoundary.s) := by ext; simp [openSquareSet]; grind
 rw [k, image_sdiff injective_firstEmbedding, image_sdiff injective_secondEmbedding, firstTubeBoundary_eq squareBoundary, secondTubeBoundary_eq squareBoundary, firstTube_eq, secondTube_eq]
 rfl

lemma firstTube_subset : firstEmbedding '' solidTorus.s ⊆ filledComplement.s := by
 rw [solidTorus, Tiny.prod_s, firstTubeBoundary_eq square]
 exact (firstTubeBoundary square).sub filledComplement (by decide +kernel)

lemma secondTube_subset : secondEmbedding '' solidTorus.s ⊆ filledComplement.s := by
 rw [solidTorus, Tiny.prod_s, secondTubeBoundary_eq square]
 exact (secondTubeBoundary square).sub filledComplement (by decide +kernel)

lemma disjoint_tubes : Disjoint (firstEmbedding '' solidTorus.s)
    (secondEmbedding '' solidTorus.s) := by
 rw [disjoint_iff_inter_eq_empty, solidTorus, Tiny.prod_s, firstTubeBoundary_eq, secondTubeBoundary_eq]
 exact (firstTubeBoundary square ∩ secondTubeBoundary square).eq (EncodedSet.empty planeTriple) (by decide +kernel)

lemma disjoint_outer_first : Disjoint (outerEmbedding '' torusBoundary.s)
    (firstEmbedding '' solidTorus.s) := by
 rw [disjoint_iff_inter_eq_empty, outerTubeBoundary_eq, solidTorus, Tiny.prod_s, firstTubeBoundary_eq]
 exact (outerTubeBoundary ∩ firstTubeBoundary square).eq (EncodedSet.empty planeTriple) (by decide +kernel)
lemma disjoint_outer_second : Disjoint (outerEmbedding '' torusBoundary.s)
    (secondEmbedding '' solidTorus.s) := by
 rw [disjoint_iff_inter_eq_empty, outerTubeBoundary_eq, solidTorus, Tiny.prod_s, secondTubeBoundary_eq]
 exact (outerTubeBoundary ∩ secondTubeBoundary square).eq (EncodedSet.empty planeTriple) (by decide +kernel)

lemma outside_eq :
    Outside.s = filledComplement.s \ (firstEmbedding '' (solidTorus.s\torusBoundary.s) ∪ secondEmbedding '' (solidTorus.s\torusBoundary.s)) := by
 rw [image_sdiff injective_firstEmbedding, image_sdiff injective_secondEmbedding, solidTorus, torusBoundary, Tiny.prod_s, Tiny.prod_s,
       firstTubeBoundary_eq, secondTubeBoundary_eq, firstTubeBoundary_eq, secondTubeBoundary_eq]
 exact Outside.eq (filledComplement \ (firstTubeBoundary square \ firstTubeBoundary squareBoundary ∪ (secondTubeBoundary square \ secondTubeBoundary squareBoundary))) (by decide +kernel)

/-- Family of meridian fillings. -/
def squareCylinder : EncodedSet ProductThreeSpace := square ×ⁿ unitSegment

structure MeridianEmbedding (z : planePair → planeTriple) where
  map : ProductThreeSpace → planeTriple
  covers : MapsTo map squareCylinder.s filledComplement.s
  cont : ContinuousOn map squareCylinder.s
  inj : InjOn map squareCylinder.s
  avoids : Disjoint (map '' squareCylinder.s) (outerEmbedding '' torusBoundary.s)
  touches : map '' squareCylinder.s ∩ z '' solidTorus.s ⊆ z '' (leftEdge.s ×ˢ squareBoundary.s)
  mark (x) : ∀ s ∈ unitSegment.s, x ∈ squareBoundary.s → map (x, s) = z (leftParam s, x)

lemma squarePair : BallPair 2 square.s squareBoundary.s := by
 rw[Pq_ball, Sq_sphere]
 exact BallPair.cube (by simp)

theorem exists_meridian_firstEmbedding : Nonempty (MeridianEmbedding firstEmbedding) := by
 let j := CompactGraph.ofInjection squarePair.edge_compact firstFaceMap (Continuous.continuousOn (by unfold firstFaceMap leftParam bottomParam; fun_prop))
      first_boundary_image firstFace_injective.injOn
 obtain ⟨p, h⟩ := squarePair.extend firstCutPair j
 let f : ProductThreeSpace → planeTriple := fun z => ((leftParam z.2, (p.extension z.1).1), (p.extension z.1).2)
 have sub : f '' squareCylinder.s ⊆ firstFilling.s := by
    rintro _ ⟨⟨x, s⟩, i, rfl⟩
    exact (mem_firstFilling ..).mpr ⟨⟨rfl, i.2⟩, p.mapsTo_extension i.1⟩
 refine ⟨f, (mapsTo_image ..).mono_right (sub.trans (firstFilling.sub filledComplement (by decide +kernel))),
      ?_, ?_, ?_, ?_, ?_⟩
 · have t := p.run_cont.comp (show ContinuousOn Prod.fst squareCylinder.s from continuous_fst.continuousOn)
        (fun _ i => i.1)
   exact ((continuousOn_const.prodMk continuous_snd.continuousOn).prodMk t.fst).prodMk t.snd
 · intro x i y u e; simp only[f, leftParam, Prod.mk.injEq] at e
   exact Prod.ext (p.run_inj i.1 u.1 (Prod.ext e.1.2 e.2)) e.1.1.2
 · rw [outerTubeBoundary_eq]
   apply Disjoint.mono_left sub
   rw [disjoint_iff_inter_eq_empty]
   exact (firstFilling ∩ outerTubeBoundary).eq (EncodedSet.empty _) (by decide +kernel)
 · rw [solidTorus, Tiny.prod_s, firstTubeBoundary_eq leftEdge, firstTubeBoundary_eq square]
   intro z a
   exact (firstFilling ∩ firstTubeBoundary square).sub (firstTubeBoundary leftEdge) (by decide +kernel)
      (show z ∈ (firstFilling ∩ firstTubeBoundary square).s from ⟨sub a.1, a.2⟩)
 intro x s _ i
 have r := p.extension_eq (h.maps (CompactGraph.ofInjection_iff.mpr ⟨i, rfl⟩))
 simp [f, firstEmbedding, r]

theorem exists_meridian_secondEmbedding : Nonempty (MeridianEmbedding secondEmbedding) := by
 let j := CompactGraph.ofInjection squarePair.edge_compact secondFaceMap (Continuous.continuousOn (by unfold secondFaceMap leftParam topParam; fun_prop))
      second_boundary_image secondFace_injective.injOn
 obtain ⟨p, h⟩ := squarePair.extend secondCutPair j
 let f : ProductThreeSpace → planeTriple := fun z => (((p.extension z.1).1, leftParam z.2), (p.extension z.1).2)
 have sub : f '' squareCylinder.s ⊆ secondFilling.s := by
    rintro _ ⟨⟨x, s⟩, i, rfl⟩
    exact (mem_secondFilling ..).mpr ⟨⟨rfl, i.2⟩, p.mapsTo_extension i.1⟩
 refine ⟨f, (mapsTo_image ..).mono_right (sub.trans (secondFilling.sub filledComplement (by decide +kernel))),
      ?_, ?_, ?_, ?_, ?_⟩
 · have t := p.run_cont.comp (show ContinuousOn Prod.fst squareCylinder.s from continuous_fst.continuousOn)
        (fun _ i => i.1)
   exact (t.fst.prodMk (continuousOn_const.prodMk continuous_snd.continuousOn)).prodMk t.snd
 · intro x i y u e; simp only[f, leftParam, Prod.mk.injEq] at e
   exact Prod.ext (p.run_inj i.1 u.1 (Prod.ext e.1.1 e.2)) e.1.2.2
 · rw [outerTubeBoundary_eq]
   apply Disjoint.mono_left sub
   rw [disjoint_iff_inter_eq_empty]
   exact (secondFilling ∩ outerTubeBoundary).eq (EncodedSet.empty _) (by decide +kernel)
 · rw [solidTorus, Tiny.prod_s, secondTubeBoundary_eq leftEdge, secondTubeBoundary_eq square]
   intro z a
   exact (secondFilling ∩ secondTubeBoundary square).sub (secondTubeBoundary leftEdge) (by decide +kernel)
      (show z ∈ (secondFilling ∩ secondTubeBoundary square).s from ⟨sub a.1, a.2⟩)
 intro x s _ i
 have r := p.extension_eq (h.maps (CompactGraph.ofInjection_iff.mpr ⟨i, rfl⟩))
 simp [f, secondEmbedding, r]

end GeometricTopology.ModelTori

end

end

end OAI
