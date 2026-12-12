import OAI.Geometry.ExoticSphere.Decomposition.PageBoundaries
import OAI.Geometry.ExoticSphere.Decomposition.VertexComplement
import OAI.Geometry.Manifold.Collars.PrismFaces

/-!
Page transport along the two corridors specifies the prism faces and their maps into the complement
of the removed vertex.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

namespace Decomposition.Western
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation
open Seams
open Sum (inl inr)
open Manifold.Surface.RiemannSphere Lattice.DoubleCover Lattice.Pants Lattice.HorizontalFace
  Lattice.CollarWidth

structure PageEquiv (w y : PageParameter) where
  point : (pageOf w).X ≃ₜ (pageOf y).X
  fiber : (pageOf w).body.inner.domain.X → (pageOf y).body.inner.domain.X
  pos : Manifold.Orientation.PreservesOrientation (pageOf w).cell.orientation (pageOf y).cell.orientation fiber
  read : ∀ x, (pageOf y).body.inner.f (fiber x) =
    point ((pageOf w).body.inner.f x)
  cuff : ∀ x t, point ((pageOf w).body.collar.map (x, t)) =
    (pageOf y).body.collar.map (x, t)

namespace PageEquiv
variable {w y : PageParameter} (t : PageEquiv w y)

lemma cuff_iff (x z h) :
    t.point x = (pageOf y).body.collar.map (z, h) ↔
      x = (pageOf w).body.collar.map (z, h) := by
  rw [← t.cuff, t.point.injective.eq_iff]

/-- Real-axis compatibility. -/
def PreservesRealAxis (t : PageEquiv w y) : Prop := ∀ x,
  (pageCoords y (t.point x)).im = 0 ↔ (pageCoords w x).im = 0

end PageEquiv

structure CorridorWidth where
  radius : ℝ
  pos : 0 < radius
  narrow : radius ≤ 1/16

namespace CorridorWidth
variable (R : CorridorWidth)

def strip : TopologicalSpace.Opens ℝ := ⟨Ioo (-R.radius) R.radius, isOpen_Ioo⟩

abbrev interval (R : CorridorWidth) : OpenManifold 1 :=
  ⟨R.strip, realLine.restrict R.strip⟩

lemma val_reg :
    R.interval.atlas.LocalDiffeo Manifold.Orientation.realLine.atlas Subtype.val :=
  SmoothStructure.localDiffeoAt_inclusion R.strip

def orientation : Orientation.Field R.interval :=
  Manifold.Orientation.pullOrientation R.val_reg Manifold.Orientation.realOrientation

lemma val_pos :
    Manifold.Orientation.PreservesOrientation R.orientation Manifold.Orientation.realOrientation
      Subtype.val :=
  Manifold.Orientation.positive_pullOrientation _ _

def center : R.strip := ⟨0, neg_lt_zero.mpr R.pos, R.pos⟩

lemma bound (v : R.strip) : |v.val| < 1/16 :=
  lt_of_lt_of_le (abs_lt.mpr v.prop) R.narrow

lemma angle_pos (c : Bool) :
    Manifold.Orientation.PreservesOrientation R.orientation
      (cond c Manifold.Orientation.circleOrientation.neg Manifold.Orientation.circleOrientation)
      (fun v => Western.baseAngle c v.val) := by
  cases c
  · exact R.val_pos.comp unitTurn_positive
  · exact R.val_pos.comp negative_baseAngle

lemma angle_emb (c) :
    IsOpenEmbedding (fun v : R.strip => Western.baseAngle c v.val) := by
  apply SmoothStructure.LocalDiffeo.isOpenEmbedding (R.angle_pos c).regular
  intro u v h
  apply Subtype.ext
  exact baseAngle_inj c (abs_lt.mpr (by
    constructor <;> linarith [(abs_lt.mp (R.bound u)), abs_lt.mp (R.bound v)])) h

end CorridorWidth

structure PageTransport (R : CorridorWidth) where
  pageEquiv : (c : Bool) → (v : R.strip) → PageEquiv middle (liftedParameter c v.val)
  axis : ∀ c, (pageEquiv c R.center).PreservesRealAxis

namespace PageTransport

variable {R : CorridorWidth} (g : PageTransport R)

def unfilledMap (c) (z : R.strip × middlePage.X) : (unfilledPage c).X :=
  pagePoint c z.1.val ((g.pageEquiv c z.1).point z.2)

lemma unfilledMap_eq_cuff (c) (z : R.strip × middlePage.X) (j : Fin (numEnds c)) (x u : Circle)
    (h : Half) :
    g.unfilledMap c z = (unfilledPage c).body.collar.map ((j, (x, u)), h) ↔
      ∃ i, endLabel c i = j ∧ holeAngle c z.1.val i = u ∧
        z.2 = middlePage.body.collar.map ((i, x), h) :=
  (liftedParameter_eq_cuff ..).trans (exists_congr fun _ =>
    and_congr_right' (and_congr_right' ((g.pageEquiv c z.1).cuff_iff ..)))

lemma unfilledMap_inside (c) (z : R.strip × middlePage.body.inner.domain.X) :
    g.unfilledMap c (Prod.map id middlePage.body.inner.f z) ∈
      range (unfilledPage c).body.inner.f := by
  rw [(unfilledPage c).body.mem_inner_iff]
  rintro ⟨⟨j, x, u⟩, e⟩
  obtain ⟨i, -, -, w⟩ := (g.unfilledMap_eq_cuff _ _ j x u 0).mp e.symm
  exact middlePage.body.inner_not_boundary z.2 ⟨(i, x), w.symm⟩

def unfilledInteriorMap (c) :
    R.strip × middlePage.body.inner.domain.X → (unfilledPage c).body.inner.domain.X :=
  (unfilledPage c).body.inner.pull _ (g.unfilledMap_inside c)

lemma unfilledMap_inside_read (c) (z) :
    (unfilledPage c).body.inner.f (g.unfilledInteriorMap c z) =
      g.unfilledMap c (z.1, middlePage.body.inner.f z.2) :=
  (unfilledPage c).body.inner.map_pull _ z

lemma unfilledMap_interiorCoords (c z) :
    interiorCoords c (g.unfilledInteriorMap c z) =
      (Western.baseAngle c z.1.val,
        pageInteriorCoords (liftedParameter c z.1.val) ((g.pageEquiv c z.1).fiber z.2)) := by
  change ((unfilledPage c).body.inner.f (g.unfilledInteriorMap c z)).val = _
  rw [g.unfilledMap_inside_read]
  refine Prod.ext rfl ?_
  exact congrArg (pageCoords _) ((g.pageEquiv c z.1).read z.2).symm

end PageTransport

structure RegularTransport {R : CorridorWidth} (g : PageTransport R) : Prop where
  con : ∀ c, Continuous (g.unfilledMap c)
  orientedInterior : ∀ c, Manifold.Orientation.PreservesOrientation
    (a := R.interval.prod middlePage.body.inner.domain)
    (Manifold.Orientation.leftFirst R.orientation middlePage.cell.orientation)
    (cond c (unfilledPage c).cell.orientation.neg (unfilledPage c).cell.orientation)
    (g.unfilledInteriorMap c)

structure OrientedTransport (R : CorridorWidth) extends PageTransport R where
  regularTransport : RegularTransport toPageTransport

namespace OrientedTransport

variable {R : CorridorWidth} (d : OrientedTransport R)

def face (c) : R.strip × middlePage.X → (filledPage c).X :=
  (fillingInclusion c).point ∘ d.unfilledMap c

def filledInteriorMap (c) :
    R.strip × middlePage.body.inner.domain.X → (filledPage c).body.inner.domain.X :=
  (fillingInclusion c).inside ∘ d.unfilledInteriorMap c

lemma filledInteriorMap_read (c z) :
    (filledPage c).body.inner.f (d.filledInteriorMap c z) =
      d.face c (z.1, middlePage.body.inner.f z.2) :=
  ((fillingInclusion c).formula _).trans (congrArg _ (d.unfilledMap_inside_read c z))

lemma positive (c) :
    Manifold.Orientation.PreservesOrientation (a := R.interval.prod middlePage.body.inner.domain)
      (Manifold.Orientation.leftFirst R.orientation middlePage.cell.orientation) (pageOrientation c)
        (d.filledInteriorMap c) := by
  cases c
  · exact (d.regularTransport.orientedInterior false).comp (fillingInclusionPos false)
  · rw [pageOrientation_true]
    exact (d.regularTransport.orientedInterior true).comp (fillingInclusionPos true).neg

lemma unfilledMap_image (c) (s : Set R.strip) :
    (d.unfilledMap c) '' (s ×ˢ univ) =
      (fun z : (unfilledPage c).X => z.val.1) ⁻¹' ((fun v : R.strip => Western.baseAngle c v.val) ''
          s) := by
  ext z
  constructor
  · rintro ⟨⟨v, x⟩, ⟨h, _⟩, rfl⟩; exact ⟨v, h, rfl⟩
  · rintro ⟨v, h, e⟩
    obtain ⟨x, rfl⟩ := (liftedParameterImage c v.val z).mpr e.symm
    obtain ⟨y, rfl⟩ := (d.pageEquiv c v).point.surjective x
    exact ⟨(v, y), ⟨h, trivial⟩, rfl⟩

lemma unfilledMap_open (c) : IsOpenEmbedding (d.unfilledMap c) := by
  have : LocallyCompactSpace R.strip := R.strip.isOpen.locallyCompactSpace
  have inj : Injective (d.unfilledMap c) := by
    rintro ⟨v, x⟩ ⟨w, y⟩ e
    have eq := congrArg (fun z => z.val.1) e
    obtain rfl : v = w := (R.angle_emb c).injective eq
    obtain rfl : x = y :=
      (d.pageEquiv c v).point.injective ((liftedParameterEmb c v.val).injective e)
    rfl
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap (d.regularTransport.con c) inj
  intro s hs
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, h, rfl⟩
  obtain ⟨k, cp, hk⟩ := exists_compact_mem_nhds z.1
  have hk' : IsOpen (d.unfilledMap c '' (interior k ×ˢ univ)) := by
    rw [d.unfilledMap_image]
    exact ((R.angle_emb c).isOpenMap _ isOpen_interior).preimage
      (continuous_fst.comp continuous_subtype_val)
  have nh := hk'.mem_nhds (mem_image_of_mem (d.unfilledMap c)
    (show z ∈ interior k ×ˢ (univ : Set middlePage.X) from
      ⟨mem_interior_iff_mem_nhds.mpr hk, trivial⟩))
  have cl : IsClosed (d.unfilledMap c '' ((k ×ˢ univ) \ s)) :=
    (((cp.prod isCompact_univ).diff hs).image (d.regularTransport.con c)).isClosed
  have nt : d.unfilledMap c z ∉ d.unfilledMap c '' ((k ×ˢ univ) \ s) := by
    rw [inj.mem_set_image]
    exact fun e => e.2 h
  filter_upwards [nh, cl.isOpen_compl.mem_nhds nt] with w hw nw
  obtain ⟨q, ⟨kq, _⟩, rfl⟩ := hw
  refine ⟨q, ?_, rfl⟩
  by_contra n
  exact nw ⟨q, ⟨⟨interior_subset kq, trivial⟩, n⟩, rfl⟩

lemma face_emb (c) : IsEmbedding (d.face c) :=
  (fillingInclusion c).emb.isEmbedding.comp (d.unfilledMap_open c).isEmbedding

lemma filledInteriorMap_open (c) : IsOpenEmbedding (d.filledInteriorMap c) := by
  apply SmoothStructure.LocalDiffeo.isOpenEmbedding (d.positive c).regular
  intro x y h
  have e := congrArg (filledPage c).body.inner.f h
  rw [d.filledInteriorMap_read, d.filledInteriorMap_read] at e
  obtain ⟨e, f⟩ := Prod.mk.inj ((d.face_emb c).injective e)
  exact Prod.ext e (middlePage.body.inner.open_emb.injective f)

/-- Exact cuff preimage, all depths. Includes the B q lift. -/
lemma face_eq_cuff (c) (z) (j : Fin 3) (x u : Circle) (h) :
    d.face c z = (filledPage c).body.collar.map ((j, (x, u)), h) ↔
      ∃ i, endLabel c i = unfilledIndex c j ∧ holeAngle c z.1.val i = u ∧
        z.2 = middlePage.body.collar.map ((i, x), h) := by
  rw [← fillingInclusion_cuff]
  exact (fillingInclusion c).emb.injective.eq_iff.trans (d.unfilledMap_eq_cuff ..)

lemma face_cuff (c) (v : R.strip) (j : Fin 3) (x : Circle) (h) :
    d.face c (v, middlePage.body.collar.map ((j.succ, x), h)) =
      (filledPage c).body.collar.map ((j, (x, holeAngle c v.val j.succ)), h) :=
  (d.face_eq_cuff ..).mpr ⟨_, endLabel_unfilledIndex c j, rfl, rfl⟩

end OrientedTransport
end Decomposition.Western

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048

open ExoticSphere.Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology
open ExoticSphere.Incidence ExoticSphere.Lattice Manifold.TorusGluing
open ExoticSphere.Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation
open ExoticSphere.Decomposition.Seams
open Sum (inl inr)

lemma ExoticSphere.Decomposition.Western.pageInSeparator_range (c) :
    range (Western.pageInSeparator c) = decomposition.reach (Western.pantsIndex c) ∪
      decomposition.reach (cableVertex c) := by
  rw [← range_ungappedVertex, ← range_ungappedVertex]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rcases (Western.vertexGluing c).cover y with ⟨z,rfl⟩ | ⟨z,rfl⟩
    · exact Or.inl ⟨_, (Western.pageInSeparatorP c z).symm⟩
    · exact Or.inr ⟨_, (Western.pageInSeparatorQ c z).symm⟩
  · rintro (⟨z,rfl⟩|⟨z,rfl⟩)
    · exact ⟨_, Western.pageInSeparatorP c z⟩
    · exact ⟨_, Western.pageInSeparatorQ c z⟩

lemma ExoticSphere.Decomposition.Western.corridorWidth_kept {i : Seam} (h : i ≠ 3) :
    decomposition.reach i ⊆ range westComplement.inclusion.f := by
  erw [westComplement_range]
  rintro y (⟨x,rfl⟩ | w)
  · exact mt (vertexInSeparator_mem i 3 x).mp h
  · obtain ⟨s, ⟨x, t⟩, e, rfl⟩ := mem_iUnion.mp w
    change slotInSeparator s x t ∉ _
    rw [← extendedSlot_slot, extendedSlot_vertexInSeparator]
    · rcases e with ⟨rfl,l⟩|⟨rfl,r⟩
      · exact not_or.mpr ⟨fun g => h g.1, fun g => (not_le.mpr (lt_of_le_of_lt l zero_lt_one)) g.2⟩
      · exact not_or.mpr ⟨fun g => (not_le.mpr (lt_of_lt_of_le (by norm_num) r)) g.2,
            fun g => h g.1⟩
    · constructor
      · linarith [t.prop.1]
      · linarith [t.prop.2]

lemma ExoticSphere.Decomposition.Western.pageInSeparator_kept (c) :
    range (Western.pageInSeparator c) ⊆ range westComplement.inclusion.f := by
  rw [Western.pageInSeparator_range]
  exact union_subset (Western.corridorWidth_kept (by cases c <;> decide)) (Western.corridorWidth_kept (by cases c <;> decide))

lemma ExoticSphere.Decomposition.Western.pageInSeparator_disjoint :
    Disjoint (range (Western.pageInSeparator false)) (range (Western.pageInSeparator true)) := by
  apply disjoint_left.mpr
  rintro _ ⟨x, rfl⟩ ⟨y, h⟩
  exact Sum.inr_ne_inl (Western.exteriorGluing.R.emb.injective
      (Western.exteriorInSeparatorEmb.injective h))

def ExoticSphere.Decomposition.Western.pageInComplement (c) :
    Manifold.Collars.OrientedEmbedding (Western.filledPage c).toCollaredPiece.inside
      westComplement.interior.neg :=
  westComplement.inclusion.neg.factorIn
    ⟨_, Western.pageInSeparatorPos c, (Western.pageInSeparatorEmb c).injective.comp
        (Western.filledPage c).body.inner.open_emb.injective⟩
    (by rintro _ ⟨x, rfl⟩; exact Western.pageInSeparator_kept c (mem_range_self _))

lemma ExoticSphere.Decomposition.Western.pageInComplement_f (c x) :
    westComplement.inclusion.f ((Western.pageInComplement c).f x) = Western.pageInSeparator c
      ((Western.filledPage c).body.inner.f x) :=
  by
    change westComplement.inclusion.neg.f _ = _
    unfold Western.pageInComplement
    rw [Manifold.Collars.OrientedEmbedding.factorIn_f]
    rfl

lemma ExoticSphere.Decomposition.Western.pageInComplement_disjoint :
    Disjoint (range (Western.pageInComplement false).f)
      (range (Western.pageInComplement true).f) := by
  apply disjoint_left.mpr
  rintro _ ⟨x, rfl⟩ ⟨y, h⟩
  have e := congrArg westComplement.inclusion.f h
  rw [Western.pageInComplement_f, Western.pageInComplement_f] at e
  exact disjoint_left.mp Western.pageInSeparator_disjoint (mem_range_self _) ⟨_, e⟩

structure ExoticSphere.Decomposition.Western.PagePresentation where
  width : Western.CorridorWidth
  orientedTransport : Western.OrientedTransport width
  cut : Manifold.Collars.CornerCut heightSplitting.westPiece
  leftPrism : Manifold.Collars.OrientedPrism cut.L (Western.orientedPage false)
  rightPrism : Manifold.Collars.OrientedPrism cut.R (Western.orientedPage true)
  seamPrism : Manifold.Collars.OrientedPrism cut.seam Western.middlePage
  faceB : (Western.filledPage false).X → cut.leftExteriorPiece.X
  faceC : (Western.filledPage true).X → cut.rightExteriorPiece.X
  readB : cut.leftExteriorMap ∘ faceB = leftPrism.prism.bottom
  readC : cut.rightExteriorMap ∘ faceC = rightPrism.prism.top
  pageInSeparatorB : cut.edgeL ∘ faceB = Western.pageInSeparator false
  pageInSeparatorC : cut.edgeR ∘ faceC = Western.pageInSeparator true

namespace ExoticSphere.Decomposition.Western.PagePresentation
variable (a : PagePresentation)

def toWestPages : WestPages westComplement where
  cut := a.cut
  leftPrism := a.leftPrism.prism
  rightPrism := a.rightPrism.prism
  seamPrism := a.seamPrism.prism
  faceB := a.faceB
  faceC := a.faceC
  readB := a.readB
  readC := a.readC
  reachB := by erw [a.pageInSeparatorB]; exact pageInSeparator_range false
  reachC := by erw [a.pageInSeparatorC]; exact pageInSeparator_range true
  leftToWest := pageInComplement false
  rightToWest := pageInComplement true
  viaB := by rw [← comp_assoc, a.pageInSeparatorB]; exact funext (pageInComplement_f false)
  viaC := by rw [← comp_assoc, a.pageInSeparatorC]; exact funext (pageInComplement_f true)

lemma apart :
    Disjoint (range a.toWestPages.leftToWest.f) (range a.toWestPages.rightToWest.f) :=
  pageInComplement_disjoint

end ExoticSphere.Decomposition.Western.PagePresentation

end

end OAI.Geometry
