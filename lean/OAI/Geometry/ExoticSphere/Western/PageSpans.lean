import OAI.Geometry.ExoticSphere.Excision.FlankingEmbeddings
import OAI.Geometry.ExoticSphere.VacuumGluing
import OAI.Geometry.ExoticSphere.Western.BalancedCap
import OAI.Geometry.Skein.OrientedPages
import OAI.Geometry.Skein.SeamAction.CollarRescaling

/-!
The compression spans of the small pages agree with the gluing and equatorial spans on the
distinguished objects.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Western.Compression
open Skein.SeamAction Decomposition PageFibration Skein.EnhancedSewing
open Manifold.Cutting Manifold.TangentOrientation
open Manifold.Gluing hiding ClosedSpan

open Function Set Filter _root_.Topology

private lemma from_sides {Y : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y}
    (S : Cutting P Q)
    {N : Manifold.Collars.OrientedManifold 3} {f g : Manifold.Collars.OrientedEmbedding S.whole N}
    (l : ∀ x, f.f (S.split.left.f x) = g.f (S.split.left.f x))
    (r : ∀ x, f.f (S.split.right.f x) = g.f (S.split.right.f x)) : f = g := by
  apply Manifold.Collars.OrientedEmbedding.ext_fun
  funext z
  rcases S.cover z with ⟨x,rfl⟩|⟨b,x,rfl⟩
  · have h (p : Manifold.Collars.OrientedEmbedding S.whole N) :
        Tendsto (fun t => p.f (S.split.tube (x, t)))
        (𝓝[≠] (0 : Band)) (𝓝 (p.f (S.splittingData.midsection x))) :=
      ((p.embedding.continuous.comp S.split.isOpenEmbedding_tube.continuous).comp
        (continuous_const.prodMk continuous_id)).continuousWithinAt
    refine tendsto_nhds_unique ((h f).congr' ?_) (h g)
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨b, u, rfl⟩ := (signed_cases t).resolve_left ht
    rw [← S.insert_collarMap]
    cases b
    · exact l _
    · exact r _
  cases b
  · exact l x
  · exact r x

private lemma boundary_orientation {M : Manifold.Collars.CollaredPiece 2}
    {N : Manifold.Collars.OrientedBody M.bd} (i : Manifold.Collars.CollarEmbedding M N.toPiece)
    (h : i.boundaryEmbedding.f = id) :
    Orientation.boundary N.toRegionOver N.orientation = M.cell.frame.orientation.neg := by
  change N.toPiece.orientedBoundary.orientation = M.orientedBoundary.orientation.neg.neg
  rw [AtlasOrientation.neg_neg]
  have p := i.boundaryEmbedding.preservesOrientation
  rw [h] at p
  exact (Manifold.Orientation.PreservesOrientation.identity _).uniq p

private def boundaryEmbedding {Y Y' : Manifold.Collars.OrientedManifold 2} {P : BoundaryPiece Y}
    {Q : BoundaryPiece Y'}
    (i : Manifold.Collars.CollarEmbedding P.chamber Q.chamber) :
      Manifold.Collars.OrientedEmbedding Y Y' where
  f := i.boundaryEmbedding.f
  inj := i.boundaryEmbedding.inj
  preservesOrientation := by
    have h := i.boundaryEmbedding.preservesOrientation.neg
    change Manifold.Orientation.PreservesOrientation (Orientation.boundary _ _).neg
      (Orientation.boundary _ _).neg _ at h
    rw [P.boundaryOrientation, Q.boundaryOrientation, AtlasOrientation.neg_neg,
        AtlasOrientation.neg_neg] at h
    exact h

private def PreservesDepth {P Q : Manifold.Collars.CollaredPiece 2}
    (i : Manifold.Collars.CollarEmbedding P Q) (d : OpenUnit) :
    Prop :=
    ∀ x y (t : OpenUnit), t < d →
      (i.inside.f x = Q.body.innerCollar (y, t) ↔
       ∃ z, x = P.body.innerCollar (z, t) ∧ y = i.boundaryEmbedding.f z)

private lemma eventually_preserves_depth {P Q : Manifold.Collars.CollaredPiece 2}
    (i : Manifold.Collars.CollarEmbedding P Q) :
    ∀ᶠ d in atBot, PreservesDepth i d := by
  obtain ⟨r, pos, h⟩ := i.meets
  filter_upwards [eventually_le_atBot (⟨r.val, pos, r.2.2⟩ : OpenUnit)] with d hd x y t ht
  rw [← Q.body.inner.open_emb.injective.eq_iff,
    Q.body.map_innerCollar]
  change (Q.interiorInclusion ∘ i.inside.f) x = Q.collar y (toHalf t) ↔ _
  rw [← i.interior, comp_apply, h _ _ _ (ht.le.trans hd)]
  refine exists_congr fun z => and_congr ?_ Iff.rfl
  rw [show P.collar z (toHalf t) = P.interiorInclusion (P.body.innerCollar (z, t))
    from (P.body.map_innerCollar (z, t)).symm]
  exact P.body.inner.open_emb.injective.eq_iff

variable {r : HeightSplitting} {p : SeamDecomposition r} {o : WestComplement p} {a : WestPages o}
  (t : CompressedPages a)

private def CompatibleDepth (d : OpenUnit) :=
  PreservesDepth t.i d ∧ PreservesDepth t.j d ∧ PreservesDepth t.seamEmbedding d ∧
    PreservesDepth t.leftExterior d ∧ PreservesDepth t.rightExterior d ∧
  PreservesDepth t.leftEmbedding d ∧ PreservesDepth t.rightEmbedding d

private lemma exists_common_depth : ∃ d, CompatibleDepth t d :=
  ((eventually_preserves_depth t.i).and ((eventually_preserves_depth t.j).and
        ((eventually_preserves_depth t.seamEmbedding).and
    ((eventually_preserves_depth t.leftExterior).and
        ((eventually_preserves_depth t.rightExterior).and
          ((eventually_preserves_depth t.leftEmbedding).and
      (eventually_preserves_depth t.rightEmbedding))))))).exists

private def commonDepth := (exists_common_depth t).choose

private lemma compatible_depth : CompatibleDepth t (commonDepth t) :=
  (exists_common_depth t).choose_spec

abbrev boundary := t.D.cell.frame

abbrev centralPage := t.D.cell.side

def leftPage : BoundaryPiece (Compression.boundary t) :=
  .ofEast t.P (boundary_orientation t.i t.i_boundary)

def rightPage : BoundaryPiece (Compression.boundary t) :=
  .ofEast t.Q (boundary_orientation t.j t.j_boundary)

def leftSpan := Cutting.standard (leftPage t) (centralPage t)

def rightSpan := Cutting.standard (centralPage t) (rightPage t)

def joinedSpan : Cutting (leftPage t) (rightPage t) :=
  ⟨_, t.cut⟩

private def leftPageEmbeddingAt :
    PieceEmbeddingAt (commonDepth t) (.refl _) (centralPage t) (leftPage t) :=
  ⟨t.i.inside, by have k := (compatible_depth t).1; unfold PreservesDepth at k; rw [t.i_boundary] at k; exact k⟩

private def rightPageEmbeddingAt :
    PieceEmbeddingAt (commonDepth t) (.refl _) (centralPage t) (rightPage t) :=
  ⟨t.j.inside, by have k := (compatible_depth t).2.1; unfold PreservesDepth at k; rw [t.j_boundary] at k; exact k⟩

def leftPageEmbedding : PieceEmbedding (.refl _) (centralPage t) (leftPage t) :=
  (leftPageEmbeddingAt t).collarRescaling

def rightPageEmbedding : PieceEmbedding (.refl _) (centralPage t) (rightPage t) :=
  (rightPageEmbeddingAt t).collarRescaling

lemma isotopic_leftPageEmbedding : IsotopicEmbedding t.i.inside (leftPageEmbedding t).place :=
  (leftPageEmbeddingAt t).collarRescaling_isotopic

lemma isotopic_rightPageEmbedding : IsotopicEmbedding t.j.inside (rightPageEmbedding t).place :=
  (rightPageEmbeddingAt t).collarRescaling_isotopic

def leftBoundaryMap :
    Manifold.Collars.OrientedEmbedding (Compression.boundary t) a.leftPrism.pageCell.frame :=
  boundaryEmbedding (P := leftPage t) (Q := a.leftPrism.pageCell.side) t.leftEmbedding

def rightBoundaryMap :
    Manifold.Collars.OrientedEmbedding (Compression.boundary t) a.rightPrism.pageCell.frame :=
  boundaryEmbedding (P := rightPage t) (Q := a.rightPrism.pageCell.side) t.rightEmbedding

def centralBoundaryMap :
    Manifold.Collars.OrientedEmbedding (Compression.boundary t)
      a.cut.seam.toCollaredPiece.cell.frame :=
  boundaryEmbedding (P := centralPage t) (Q := a.cut.seam.toCollaredPiece.cell.side) t.seamEmbedding

private def leftCuffAt :
    PieceEmbeddingAt (commonDepth t) (leftBoundaryMap t) (leftPage t) a.leftPrism.pageCell.side :=
  ⟨t.leftEmbedding.inside, (compatible_depth t).2.2.2.2.2.1⟩

private def rightCuffAt :
    PieceEmbeddingAt (commonDepth t) (rightBoundaryMap t) (rightPage t)
      a.rightPrism.pageCell.side :=
  ⟨t.rightEmbedding.inside, (compatible_depth t).2.2.2.2.2.2⟩

private def centralCuffAt :
    PieceEmbeddingAt (commonDepth t) (centralBoundaryMap t) (centralPage t)
      a.cut.seam.toCollaredPiece.cell.side :=
  ⟨t.seamEmbedding.inside, (compatible_depth t).2.2.1⟩

def leftCuff : PieceEmbedding (leftBoundaryMap t) (leftPage t) a.leftPrism.pageCell.side :=
  (leftCuffAt t).collarRescaling

def rightCuff : PieceEmbedding (rightBoundaryMap t) (rightPage t) a.rightPrism.pageCell.side :=
  (rightCuffAt t).collarRescaling

def centralCuff :
    PieceEmbedding (centralBoundaryMap t) (centralPage t) a.cut.seam.toCollaredPiece.cell.side :=
  (centralCuffAt t).collarRescaling

lemma isotopic_leftCuff : IsotopicEmbedding t.leftEmbedding.inside (leftCuff t).place :=
  (leftCuffAt t).collarRescaling_isotopic

lemma isotopic_rightCuff : IsotopicEmbedding t.rightEmbedding.inside (rightCuff t).place :=
  (rightCuffAt t).collarRescaling_isotopic

lemma isotopic_centralCuff : IsotopicEmbedding t.seamEmbedding.inside (centralCuff t).place :=
  (centralCuffAt t).collarRescaling_isotopic

variable (rd : BoundaryCuts a.cut)

private def leftSeamAt :
    PieceEmbeddingAt (commonDepth t) (centralBoundaryMap t) (leftPage t) rd.leftPage :=
  .mkWest t.leftExterior.inside
    (by have k := (compatible_depth t).2.2.2.1; unfold PreservesDepth at k; rw [t.b_boundary] at k; exact k)

private def rightSeamAt :
    PieceEmbeddingAt (commonDepth t) (centralBoundaryMap t) (rightPage t) rd.rightPage :=
  ⟨t.rightExterior.inside,
    by have k := (compatible_depth t).2.2.2.2.1; unfold PreservesDepth at k; rw [t.c_boundary] at k; exact k⟩

def leftSeam : PieceEmbedding (centralBoundaryMap t) (leftPage t) rd.leftPage :=
  (leftSeamAt t rd).collarRescaling

def rightSeam : PieceEmbedding (centralBoundaryMap t) (rightPage t) rd.rightPage :=
  (rightSeamAt t rd).collarRescaling

def leftCapMap : CutEmbedding (leftBoundaryMap t) (leftSpan t) t.leftEquator.capSpan :=
  .glue _ _ (leftCuff t) ((leftPageEmbedding t).thenP (leftCuff t))

def rightCapMap : CutEmbedding (rightBoundaryMap t) (rightSpan t) t.rightEquator.capSpan :=
  .glue _ _ ((rightPageEmbedding t).thenP (rightCuff t)) (rightCuff t)

def leftSpanMap : CutEmbedding (centralBoundaryMap t) (leftSpan t) rd.pairL :=
  .glue _ _ (leftSeam t rd) (centralCuff t)

def rightSpanMap : CutEmbedding (centralBoundaryMap t) (rightSpan t) rd.pairR :=
  .glue _ _ (centralCuff t) (rightSeam t rd)

def joinedSpanMap : CutEmbedding (centralBoundaryMap t) (joinedSpan t) rd.pair :=
  .glue _ _ (leftSeam t rd) (rightSeam t rd)

private def leftSpanMapAt :
    CutEmbeddingAt (commonDepth t) (centralBoundaryMap t) (leftSpan t) rd.pairL :=
  .glue _ _ (leftSeamAt t rd) (centralCuffAt t)

private def rightSpanMapAt :
    CutEmbeddingAt (commonDepth t) (centralBoundaryMap t) (rightSpan t) rd.pairR :=
  .glue _ _ (centralCuffAt t) (rightSeamAt t rd)

private def joinedSpanMapAt :
    CutEmbeddingAt (commonDepth t) (centralBoundaryMap t) (joinedSpan t) rd.pair :=
  .glue _ _ (leftSeamAt t rd) (rightSeamAt t rd)

private def leftCapMapAt :
    CutEmbeddingAt (commonDepth t) (leftBoundaryMap t) (leftSpan t) t.leftEquator.capSpan :=
  .glue _ _ (leftCuffAt t) ((leftPageEmbeddingAt t).thenP (leftCuffAt t))

private def rightCapMapAt :
    CutEmbeddingAt (commonDepth t) (rightBoundaryMap t) (rightSpan t) t.rightEquator.capSpan :=
  .glue _ _ ((rightPageEmbeddingAt t).thenP (rightCuffAt t)) (rightCuffAt t)

private lemma map_left {b : OpenManifold 2} {Y : Manifold.Collars.OrientedManifold 3}
    {L R : Manifold.Collars.OrientedBody b} {P : Manifold.Collars.CollaredPiece 2}
    (s : Manifold.Collars.OrientedCut Y L R) (f : Manifold.Collars.CollarEmbedding P L.toPiece)
      (x) :
    s.left.f (f.inside.f x) = s.i (f.f (P.interiorInclusion x)) := by
  rw [s.viaLeft]
  exact congrArg s.i (congrFun f.interior.symm x)

private lemma level_at {P Q : Manifold.Collars.CollaredPiece 2}
    (f : Manifold.Collars.CollarEmbedding P Q) (x) :
    Q.interiorInclusion (f.inside.f x) = f.f (P.interiorInclusion x) :=
  congrFun f.interior.symm x

private lemma map_right {b : OpenManifold 2} {Y : Manifold.Collars.OrientedManifold 3}
    {L R : Manifold.Collars.OrientedBody b} {P : Manifold.Collars.CollaredPiece 2}
    (s : Manifold.Collars.OrientedCut Y L R) (f : Manifold.Collars.CollarEmbedding P R.toPiece)
      (x) :
    s.right.f (f.inside.f x) = s.j (f.f (P.interiorInclusion x)) := by
  rw [s.viaRight]
  exact congrArg s.j (congrFun f.interior.symm x)

private lemma left_placements_eq :
    (leftSpanMapAt t rd).place = (leftCapMapAt t).place := by
  apply from_sides (leftSpan t) <;> intro x
  · rw [CutEmbeddingAt.left, CutEmbeddingAt.left]
    change rd.left.left.f (t.leftExterior.inside.f x) = t.leftEquator.left.f
      (t.leftEmbedding.inside.f x)
    rw [map_left, rd.read_left.1]
    refine (congrFun t.leftExterior_eq _).trans ?_
    rw [t.leftEquator.viaLeft]
    exact congrArg _ (congrFun t.leftEmbedding.interior x)
  · rw [CutEmbeddingAt.right, CutEmbeddingAt.right]
    change rd.left.right.f (t.seamEmbedding.inside.f x) = t.leftEquator.right.f
      (t.leftEmbedding.inside.f (t.i.inside.f x))
    rw [map_right, map_right, level_at, rd.read_left.2]
    exact congrFun t.leftSeam_eq _

/-- Through both C cuts. -/
private lemma right_placements_eq :
    (rightSpanMapAt t rd).place = (rightCapMapAt t).place := by
  apply from_sides (rightSpan t) <;> intro x
  · rw [CutEmbeddingAt.left, CutEmbeddingAt.left]
    change rd.right.left.f (t.seamEmbedding.inside.f x) = t.rightEquator.left.f
      (t.rightEmbedding.inside.f (t.j.inside.f x))
    rw [rd.right.viaLeft, t.rightEquator.viaLeft, comp_apply, comp_apply]
    rw [rd.read_right.1]
    change a.cut.rightSeamMap (a.cut.seam.toCollaredPiece.interiorInclusion _) =
      t.rightEquator.i (a.rightPrism.page.toCollaredPiece.interiorInclusion _)
    rw [level_at, level_at, level_at]
    exact congrFun t.rightSeam_eq _
  · rw [CutEmbeddingAt.right, CutEmbeddingAt.right]
    change rd.right.right.f (t.rightExterior.inside.f x) = t.rightEquator.right.f
      (t.rightEmbedding.inside.f x)
    rw [map_right, map_right, rd.read_right.2]
    exact congrFun t.rightExterior_eq _

private lemma joined_placement_eq :
    (joinedSpanMapAt t rd).place = t.inclusion.comp o.inclusion := by
  apply from_sides (joinedSpan t) <;> intro x
  · rw [CutEmbeddingAt.left]
    change rd.outside.left.f (t.leftExterior.inside.f x) = o.inclusion.f
      (t.inclusion.f (t.cut.left.f _))
    rw [map_left, t.cut.viaLeft, rd.read_out.1]
    exact congrFun t.inclusion_left _
  · rw [CutEmbeddingAt.right]
    change rd.outside.right.f (t.rightExterior.inside.f x) = o.inclusion.f
      (t.inclusion.f (t.cut.right.f _))
    rw [map_right, t.cut.viaRight, rd.read_out.2]
    exact congrFun t.inclusion_right _

lemma isotopic_left :
    IsotopicEmbedding (leftCapMap t).place (leftSpanMap t rd).place := by
  rw [← show (leftCapMapAt t).collarRescaling = leftCapMap t from
        CutEmbeddingAt.ext_sides rfl ((leftPageEmbeddingAt t).collarRescaling_thenP (leftCuffAt t)),
      ← show (leftSpanMapAt t rd).collarRescaling = leftSpanMap t rd from CutEmbeddingAt.ext_sides rfl rfl]
  refine (leftCapMapAt t).collarRescaling_isotopic.symm.trans ?_
  rw [← left_placements_eq t rd]
  exact CutEmbeddingAt.collarRescaling_isotopic _

lemma isotopic_right :
    IsotopicEmbedding (rightCapMap t).place (rightSpanMap t rd).place := by
  rw [← show (rightCapMapAt t).collarRescaling = rightCapMap t from
        CutEmbeddingAt.ext_sides ((rightPageEmbeddingAt t).collarRescaling_thenP (rightCuffAt t)) rfl,
      ← show (rightSpanMapAt t rd).collarRescaling = rightSpanMap t rd from CutEmbeddingAt.ext_sides rfl rfl]
  refine (rightCapMapAt t).collarRescaling_isotopic.symm.trans ?_
  rw [← right_placements_eq t rd]
  exact CutEmbeddingAt.collarRescaling_isotopic _

lemma isotopic_joint :
    IsotopicEmbedding (t.inclusion.comp o.inclusion) (joinedSpanMap t rd).place := by
  rw [← show (joinedSpanMapAt t rd).collarRescaling =
      joinedSpanMap t rd from CutEmbeddingAt.ext_sides rfl rfl,
      ← joined_placement_eq t rd]
  exact CutEmbeddingAt.collarRescaling_isotopic _

end Western.Compression

namespace Western.Compression
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Skein.EnhancedSewing Skein.SeamAction
  Decomposition PageFibration
open Skein.VacuumPlacement Excision.ChamberOverlap OAI.CategoryTheory.BigradedDG.Morita.Pointed
  OAI.CategoryTheory.BigradedDG.Morita.ShiftedRepresentable

section
variable (R : PhasedCategories) {Y Y' : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y}
  {P' Q' : BoundaryPiece Y'}
    {S : Cutting P Q} {S' : Cutting P' Q'} {k : Manifold.Collars.OrientedEmbedding Y Y'}

abbrev positiveCategory (P : BoundaryPiece Y) :=
  EnhancedSewing.Corner.pieceCategory R .lifted P.cell

abbrev negativeCategory (P : BoundaryPiece Y) := EnhancedSewing.Corner.pieceCategory R .lifted P.neg

abbrev spanCategory (S : Cutting P Q) := EnhancedSewing.Corner.ambientCategory R .lifted S.whole

abbrev pagePushforward (f : PieceEmbedding k P P') :
    PointedFunctor (positiveCategory R P) (positiveCategory R P') :=
  pushforward R .lifted _ _ f.place

abbrev spanAction (w : CutEmbedding k S S') :
    PointedFunctor (spanCategory R S) (spanCategory R S') :=
  pushforward R .lifted S.whole.withoutBoundary S'.whole.withoutBoundary w.place

abbrev pairing (c : Gluing) (S : Cutting P Q) (v : KernelClass (spanCategory R S) atObjectUnit) :
    KernelClass (negativeCategory R P) (positiveCategory R Q).op :=
  ((EnhancedSewing.Corner.glue R .lifted c S.split).kernel ≫ᶜ v).split

end

variable {r : HeightSplitting} {p : SeamDecomposition r} {o : WestComplement p} {a : WestPages o}
variable (R : PhasedCategories) (c : Gluing) (t : CompressedPages a)

structure CompressedVacuum where
  module : Morita.PointedLeftModule (spanCategory R (joinedSpan t)).A emptyTangle
  pairing_eq :
    pairing R c (joinedSpan t) module.kernelClass =
      (EnhancedSewing.Corner.reflect R .lifted t.P).kernel ≫ᶜ
        ((pagePushforward R (rightPageEmbedding t)).rightAdjoint ≫ᶜ (pagePushforward R (leftPageEmbedding t)).kernel).transpose

abbrev pageCorner := atObject (Cap.PairSubcategory R c t) (Cap.pairVacuum t)

abbrev leftInclusion := EnhancedSewing.Corner.PieceLabels.allLabels R .lifted t.P

abbrev rightInclusion := EnhancedSewing.Corner.PieceLabels.allLabels R .lifted t.Q

abbrev cornerInclusion :
    PointedFunctor (pageCorner R c t) (EnhancedSewing.Corner.ambientCategory R .lifted
        o.interior) :=
  .of _ _ (Cap.pairInclusion R c t) (Cap.glue_vacuum ..)

abbrev comparison :
    PointedFunctor (spanCategory R (joinedSpan t)) (EnhancedSewing.Corner.ambientCategory R .lifted
        o.interior) :=
  pushforward R .lifted t.compressedBoundary.withoutBoundary o.interior.withoutBoundary t.inclusion

lemma ff_cornerInclusion : (cornerInclusion R c t).FullyFaithful :=
  (PointedFunctor.fullyFaithful_of (X := pageCorner R c t)
      (Y := EnhancedSewing.Corner.ambientCategory R .lifted o.interior)
    (Cap.pairInclusion R c t) (Cap.glue_vacuum R c t)).mpr (Cap.pairInclusion_fullyFaithful R c t)

lemma sends_cornerInclusion (x : pageCorner R c t) :
    (cornerInclusion R c t).Represents x (Cap.glue R c t x) :=
  PointedFunctor.represents_of (X := pageCorner R c t) (Y := EnhancedSewing.Corner.ambientCategory
      R .lifted o.interior)
    (Cap.pairInclusion R c t) (Cap.glue_vacuum R c t) x

variable {R} (D : CategoryAction R .lifted)
include D

lemma iso_comparison : (comparison R t).IsEquivalence :=
  pushforward_iso_of_compresses D _ _ _ t.compresses

omit D in
lemma sends_comparison (x : pageCorner R c t) :
    (comparison R t).Represents (EnhancedSewing.Corner.gluedLabel c t.cut (leftInclusion R t)
        (rightInclusion R t) x) (Cap.glue R c t x) :=
  pushforward_sends R .lifted t.compressedBoundary.withoutBoundary o.interior.withoutBoundary
    t.inclusion (c.join t.cut 0 x.1.minus x.2)

def cornerDiagram :
    EnhancedSewing.Corner.Presentation c t.cut (leftInclusion R t) (rightInclusion R t) where
  category := (pageCorner R c t).A
  inclusion := cornerInclusion R c t ≫ᵥ (iso_comparison t D).inv
  fullyFaithful := (ff_cornerInclusion R c t).compose (iso_comparison t D).iso_inv.fullyFaithful
  inclusion_obj x := by
    apply PointedFunctor.represents_compose (sends_cornerInclusion R c t x)
    apply (iso_comparison t D).represents_inv.mpr
    exact sends_comparison c t x

lemma inclusion_eq : (cornerDiagram c t D).inclusion ≫ᵥ comparison R t = cornerInclusion R c t := by
  change (cornerInclusion R c t ≫ᵥ (iso_comparison t D).inv) ≫ᵥ _ = _
  rw [PointedFunctor.assoc, PointedFunctor.IsEquivalence.inv_compose, PointedFunctor.compose_unit]

variable {c t}
namespace CompressedVacuum
variable (m : CompressedVacuum R c t)

def restrictedModule : Morita.PointedLeftModule (Cap.PairSubcategory R c t) (Cap.pairVacuum t) :=
  (cornerDiagram c t D).restrict m.module

lemma restriction_eq :
    (m.restrictedModule D).kernelClass = (cornerDiagram c t D).inclusion.kernel ≫ᶜ
      m.module.kernelClass :=
  EnhancedSewing.Corner.Presentation.restrict_class ..

lemma sewn_restriction_eq :
    ((cornerDiagram c t D).pullPairing (m.restrictedModule D)).kernelClass =
      ((pagePushforward R (rightPageEmbedding t)).rightAdjoint ≫ᶜ (pagePushforward R
            (leftPageEmbedding t)).kernel).transpose := by
  let P := leftInclusion R t
  let Q := rightInclusion R t
  have h :
      P.oppositeInclusion.kernel ≫ᶜ (EnhancedSewing.Corner.reflect R .lifted t.P).kernel =
        KernelClass.unit _ := by
    rw [← PointedFunctor.kernel_compose, P.oppositeInclusion_reflect, PointedFunctor.kernel_op]
    change (PointedFunctor.unit _).rightAdjoint.transpose = _
    rw [PointedFunctor.rightAdjoint_unit, KernelClass.transpose_unit]
  have k : Q.inclusion.kernel.transpose = KernelClass.unit _ := by
    change (PointedFunctor.unit _).kernel.transpose = _
    rw [PointedFunctor.kernel_unit, KernelClass.transpose_unit]
  rw [restrictedModule, EnhancedSewing.Corner.Presentation.pullPairing_restrict]
  change P.oppositeInclusion.kernel ≫ᶜ pairing R c (joinedSpan t) m.module.kernelClass ≫ᶜ
    Q.inclusion.kernel.transpose = _
  erw [m.pairing_eq, k, KernelClass.compose_unit, ← KernelClass.assoc, h, KernelClass.unit_compose]

lemma compressionData_word (j : Morita.RightAdjoint (Cap.rightArm R t)) :
    Nonempty (Morita.PointedEquivalence (Cap.barModule R t j)
      ((cornerDiagram c t D).pullPairing (m.restrictedModule D))) := by
  rw [← KernelClass.eq_iff, m.sewn_restriction_eq]
  unfold pagePushforward
  erw [← pushforward_isotopic D _ _ (isotopic_leftPageEmbedding t),
      ← pushforward_isotopic D _ _ (isotopic_rightPageEmbedding t)]
  unfold pushforward
  erw [PointedFunctor.kernel_atEq, PointedFunctor.rightAdjoint_atEq j,
      ← KernelClass.comp_eq, ← KernelClass.transpose_eq]
  rfl

def compressionData : Cap.BalancedPair R c t where
  pair := (cornerDiagram c t D).pairing
  balancedModule := m.restrictedModule D
  rightAdjoint := (Cap.rightArm R t).rightAdjointData
  restrict_eq_bar := Classical.choice (m.compressionData_word D _)

def gluing (rd : BoundaryCuts a.cut) (K : Cap.CapModule R r)
    (h :
      (cornerDiagram c t D).inclusion.kernel ≫ᶜ m.module.kernelClass =
      (cornerDiagram c t D).inclusion.kernel ≫ᶜ (spanAction R (joinedSpanMap t rd)).kernel ≫ᶜ K.kernelClass) :
    (m.compressionData D).CapRestriction K := Classical.choice (by
  let i := pushforward R .lifted o.interior.withoutBoundary r.Y.withoutBoundary o.inclusion
  have e : spanAction R (joinedSpanMap t rd) = comparison R t ≫ᵥ i :=
    (pushforward_isotopic D t.compressedBoundary.withoutBoundary r.Y.withoutBoundary (isotopic_joint t rd).symm).trans
      (pushforward_comp D t.compressedBoundary.withoutBoundary o.interior.withoutBoundary r.Y.withoutBoundary ..)
  have u : i.kernel = (Cap.pointedInclusion R o).kernelClass := PointedFunctor.kernel_atEq ..
  change Nonempty (Morita.PointedEquivalence (m.restrictedModule D) _)
  rw [← KernelClass.eq_iff, m.restriction_eq, h]
  erw [e, PointedFunctor.kernel_compose (comparison R t) i, KernelClass.assoc
      (comparison R t).kernel, ← KernelClass.assoc,
    ← PointedFunctor.kernel_compose (cornerDiagram c t D).inclusion, inclusion_eq, u, cornerInclusion, PointedFunctor.kernel_atEq]
  rfl)

end CompressedVacuum
end Western.Compression

end

end OAI.Geometry.ExoticSphere
