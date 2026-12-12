import OAI.Geometry.ExoticSphere.Excision.ProductEvaluation
import OAI.Geometry.ExoticSphere.Excision.WesternProductCharts
import OAI.Geometry.ExoticSphere.Western.CompressedPage

/-!
Comparing the distinguished classes of the two columns identifies the western gluing.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western.Gluing
open Compression Skein.VacuumPlacement
open OAI.CategoryTheory.DG Skein.SeamAction Skein.EnhancedSewing Decomposition Skein.Collar
  Skein.SpatialAlgebra OAI.CategoryTheory.BigradedDG.Morita.Pointed Excision.ChamberOverlap
  OAI.CategoryTheory.DG.SegalKernel OAI.CategoryTheory.DG.GrassmannH
open Manifold.Cutting Manifold.TangentOrientation
open Manifold.Gluing hiding ClosedSpan
open _root_.CategoryTheory hiding Arrow
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {D : PhasePair} {m : D.Reflection}
    {E : SplitDiagram (TermContext (BoundaryColor .lifted)) DGCat}
    {Y Y' : Manifold.Collars.OrientedManifold 2} {P Q : BoundaryPiece Y} {P' Q' : BoundaryPiece Y'}
    {S : Cutting P Q} {S' : Cutting P' Q'}
    {k : Manifold.Collars.OrientedEmbedding Y Y'}
    (r : SewingAction m E)

def PasteDiagram {I : OpenManifold 2} {L N R : Manifold.Collars.OrientedBody I}
    {A B C : Manifold.Collars.OrientedManifold 3}
    (s : CutTriple A B C L N R)
    (x : KernelClass (spanCategory m.diskAction s.pairL) atObjectUnit)
    (y : KernelClass (spanCategory m.diskAction s.pairR) atObjectUnit)
    (z : KernelClass (spanCategory m.diskAction s.pair) atObjectUnit) :=
  ∃ (P : PairedModule E s.leftPage N.side) (Q : PairedModule E N.side s.rightPage)
    (u : VacuumPoint P) (v : VacuumPoint Q),
    Compression.RepresentsVacuum r s.pairL u x ∧ Compression.RepresentsVacuum r s.pairR v y ∧
    Compression.RepresentsVacuum r s.pair (pairVertexClasses (r.segal N.side) v u) z

variable {K : Skein.BallOperations}

section

variable {R : PhasedCategories} {q : FilmEvaluation K R}
  {W : Manifold.Collars.CompactPiece 3} {H : Morita.LeftModule (R.C (boundarySite .lifted W))}

private abbrev vacuumPoint (a : FillingEvaluation q W H) {x} (e : x = emptyTangle) :=
  GrassmannH.pure (a.emptyValue x e)

private lemma vacuumPoint_pt (a : FillingEvaluation q W H) {x} (e : x = emptyTangle) :
    HEq (vacuumPoint a e) (GrassmannH.pure a.pointedModule.point) := by subst x; rfl

private lemma vacuumPoint_etch (a : FillingEvaluation q W H) {x} (e : x = emptyTangle) :
    IsMonomial ∅ (vacuumPoint a e) (a.emptyValue x e) := by
  subst x
  exact monomial_pure a.vacuum_gr

variable {s : Manifold.Collars.CornerCut W} {u : GluingAdjoints R}
    {rd : BoundaryCuts s}
    {L : Morita.LeftModule (R.C (boundarySite .lifted s.L))}
    {N : Morita.LeftModule (R.C (boundarySite .lifted s.R))}
    {a : FillingEvaluation q s.L L} {b : FillingEvaluation q s.R N}
    {J : SewnModule u rd.toCutTriple L N}

private lemma vacuumPoint_paste (z : CutEvaluation rd a b J) :
    J.pairingSp (p := 0) emptyTangle emptyTangle emptyTangle
      (vacuumPoint a (u.gluing.glue_empty rd.left _)) (vacuumPoint b
        (u.gluing.glue_empty rd.right _)) =
      vacuumPoint z.toFillingEvaluation (u.gluing.glue_empty rd.outside _) := by
  have k := (J.pairingEtch (p := 0) emptyTangle emptyTangle emptyTangle
    (vacuumPoint_etch a (u.gluing.glue_empty rd.left _)) (vacuumPoint_etch b (u.gluing.glue_empty rd.right _))
    (by simp)).monomial
  erw [← z.empty, symmDiff_self] at k
  exact k

private lemma reindex_vacuum_eq (c : FillingEvaluation q W H) {i} (e : i = emptyTangle)
    {x : H.cohomology i ()} (g : Morita.Homogeneous 0 x) (p : c.emptyValue i e = x) :
    (Morita.PointedBimodule.mk H x g).cast e rfl = c.pointedModule := by subst x i; rfl

lemma equator_point_eq {M : Manifold.Collars.CompactPiece 2} {s : Equator W M}
    {v : PrismParametrization s}
    {c : Skein.EnhancedSewing.Gluing} {d : DoubleModule R c s .lifted}
    (a : PrismEvaluation q v d) :
    d.vacuumModule = a.pointedModule :=
  reindex_vacuum_eq a.toFillingEvaluation (c.glue_empty s _) d.gluedVacuumModule.point_degree
    a.identity

end

private lemma exists_sewn_module (S : Cutting P Q) (M : S.WholeModule m.diskAction .lifted) :
    ∃ X : PairedModule E P Q, Nonempty ((r.pairingData S).Corresponds M X) :=
  ⟨_, ⟨(r.pairingData S).kernelIso M⟩⟩

private def RepresentsVacuum (S : Cutting P Q)
    (M : S.WholeModule m.diskAction .lifted)
    (x : M.grassmannH (gluingSystem.join S.split 0 emptyTangle emptyTangle) ())
    (v : KernelClass (spanCategory m.diskAction S) atObjectUnit) :=
  ∀ (A : PairedModule E P Q) (s : (r.pairingData S).Corresponds M A) (p : VacuumPoint A),
    r.evaluatePair S s (P.vacuum E) (Q.vacuum E) p = x → Compression.RepresentsVacuum r S p v

private lemma represents_vacuum (S : Cutting P Q) (M : Morita.PointedLeftModule
      (spanCategory m.diskAction S).A emptyTangle)
    (x : M.bimodule.grassmannH (gluingSystem.join S.split 0 emptyTangle emptyTangle) ())
    (h : HEq x (GrassmannH.pure M.point)) :
    Gluing.RepresentsVacuum r S M.bimodule x M.kernelClass :=
  fun _ s p e => of_insertion r S p M s ((heq_of_eq e).trans h)

section

variable {I : OpenManifold 2} {L N R : Manifold.Collars.OrientedBody I}
  {A B C : Manifold.Collars.OrientedManifold 3}
    (s : CutTriple A B C L N R)
    (M : Morita.LeftModule (m.diskAction.closedCategory .lifted A))
      (W : Morita.LeftModule (m.diskAction.closedCategory .lifted B))

private lemma pasteDiagram {x y u v w}
    (a : Gluing.RepresentsVacuum r s.pairL M x u)
    (b : Gluing.RepresentsVacuum r s.pairR W y v)
    (c : Gluing.RepresentsVacuum r s.pair (r.compositeModule s M W).paste
      ((r.compositeModule s M W).pairingSp (p := 0) emptyTangle emptyTangle emptyTangle x y) w) :
    PasteDiagram r s u v w := by
  obtain ⟨_, ⟨sl⟩⟩ := exists_sewn_module r s.pairL M
  obtain ⟨_, ⟨sr⟩⟩ := exists_sewn_module r s.pairR W
  obtain ⟨p, rfl⟩ := (r.evaluatePair_bij s.pairL sl (s.leftPage.vacuum E) (N.side.vacuum E)).2 x
  obtain ⟨d, rfl⟩ := (r.evaluatePair_bij s.pairR sr (N.side.vacuum E) (s.rightPage.vacuum E)).2 y
  exact ⟨_, _, p, d, a _ sl p rfl, b _ sr d rfl,
      c _ (r.compositeIntertwiner s.pairL s.pairR s.pair sl sr) _
    (r.coupleSp s.pairL s.pairR s.pair sl sr _ _ _ p d).symm⟩

end

lemma represents_composite {q : FilmEvaluation K m.diskAction} {W : Manifold.Collars.CompactPiece 3}
    {s : Manifold.Collars.CornerCut W} {rd : BoundaryCuts s}
    {L : Morita.LeftModule (m.diskAction.C (boundarySite .lifted s.L))}
    {N : Morita.LeftModule (m.diskAction.C (boundarySite .lifted s.R))}
    {a : FillingEvaluation q s.L L} {b : FillingEvaluation q s.R N}
    (z : CutEvaluation rd a b (r.compositeModule rd.toCutTriple L N)) :
    PasteDiagram r rd.toCutTriple a.pointedModule.kernelClass b.pointedModule.kernelClass
      z.pointedModule.kernelClass :=
  pasteDiagram r rd.toCutTriple L N
    (represents_vacuum r rd.pairL a.pointedModule _ (vacuumPoint_pt a
          (gluingSystem.glue_empty rd.left _)))
    (represents_vacuum r rd.pairR b.pointedModule _ (vacuumPoint_pt b
          (gluingSystem.glue_empty rd.right _)))
    (represents_vacuum r rd.pair z.pointedModule _ ((heq_of_eq (vacuumPoint_paste z)).trans
          (vacuumPoint_pt z.toFillingEvaluation _)))

/-! ## Side comparisons -/

variable (overture : CategoryAction m.diskAction .lifted)

include overture r in
private lemma dk (f : PieceEmbedding k P P')
    {g : Manifold.Collars.OrientedEmbedding P.chamber.inside P'.chamber.inside}
    (w : Manifold.Collars.InteriorCuts.Isotopic g f.place) (h : g.Compresses) :
    DGCat.DKEquivalence ((reindexedPageMap E f).atVertex 0) := by
  apply dk_reindexedPageMap r
  unfold pagePushforward
  erw [← pushforward_isotopic overture _ _ w]
  exact pushforward_iso_of_compresses overture _ _ _ h

variable {rt : HeightSplitting} {p : SeamDecomposition rt} {o : WestComplement p} {a : WestPages o}
    (t : CompressedPages a) (rd : BoundaryCuts a.cut)

include overture

private lemma preserves_left_cap :
    PreservesPoint 0 (reindexedPageMap E (leftCapMap t).east) (reindexedPageMap E
        (leftCapMap t).west)
      (graphPointAt r (leftPageEmbedding t)) (identityPoint r a.leftPrism.pageCell.side) :=
  preservesPoint_graphMark _ _ _ _ _ (reindexedPageMap_comp E (leftPageEmbedding t) (leftCuff t))
    (dk r overture (leftCuff t) (isotopic_leftCuff t) t.p_compresses).1
    _ (reindexedPageMap_preservesVacuum E (leftCuff t))

private lemma preserves_right_cap :
    PreservesPoint 0 (reindexedPageMap E (rightCapMap t).east) (reindexedPageMap E
        (rightCapMap t).west)
      (cographPointAt r (rightPageEmbedding t)) (identityPoint r a.rightPrism.pageCell.side) :=
  preservesPoint_cographMark _ _ _ _ _ (reindexedPageMap_comp E (rightPageEmbedding t) (rightCuff t))
    (dk r overture (rightCuff t) (isotopic_rightCuff t) t.q_compresses).1
    _ (reindexedPageMap_preservesVacuum E (rightCuff t))

private lemma preserves_left_point {P : PairedModule E rd.leftPage
      a.cut.seam.toCollaredPiece.cell.side} {u : VacuumPoint P}
    (h : Compression.RepresentsVacuum r rd.pairL u (r.cap t.leftEquator).vacuumModule.kernelClass) :
    PreservesPoint 0 (reindexedPageMap E (centralCuff t)) (reindexedPageMap E (leftSeam t rd))
      (graphPointAt r (leftPageEmbedding t)) u := by
  obtain ⟨_, i⟩ :=
    exists_vacuum_rep r (leftSpan t) (representsImage_graphPointAt r (leftPageEmbedding t)).degree_zero
  apply (RepresentsVacuum.isoOnRows_iff (leftSpanMap t rd) i h).mp
  have e : spanAction m.diskAction (leftCapMap t) = spanAction m.diskAction (leftSpanMap t rd) :=
    pushforward_isotopic overture _ _ (isotopic_left t rd)
  erw [← e]
  exact (RepresentsVacuum.isoOnRows_iff (leftCapMap t) i
      (representsVacuum_cap r t.leftEquator.capSpan)).mpr
    (preserves_left_cap r overture t)

private lemma preserves_right_point {Q : PairedModule E a.cut.seam.toCollaredPiece.cell.side
      rd.rightPage} {v : VacuumPoint Q}
    (h : Compression.RepresentsVacuum r rd.pairR v
        (r.cap t.rightEquator).vacuumModule.kernelClass) :
    PreservesPoint 0 (reindexedPageMap E (rightSeam t rd)) (reindexedPageMap E (centralCuff t))
      (cographPointAt r (rightPageEmbedding t)) v := by
  obtain ⟨_, i⟩ :=
    exists_vacuum_rep r (rightSpan t) (representsImage_cographPointAt r (rightPageEmbedding t)).degree_zero
  apply (RepresentsVacuum.isoOnRows_iff (rightSpanMap t rd) i h).mp
  have e : spanAction m.diskAction (rightCapMap t) = spanAction m.diskAction (rightSpanMap t rd) :=
    pushforward_isotopic overture _ _ (isotopic_right t rd)
  erw [← e]
  exact (RepresentsVacuum.isoOnRows_iff (rightCapMap t) i
      (representsVacuum_cap r t.rightEquator.capSpan)).mpr
    (preserves_right_cap r overture t)

lemma iso_on_paired_rows
    {z : KernelClass (spanCategory m.diskAction rd.pair) atObjectUnit}
    (h : PasteDiagram r rd.toCutTriple (r.cap t.leftEquator).vacuumModule.kernelClass
        (r.cap t.rightEquator).vacuumModule.kernelClass z) :
    IsoOnRows (pairedRows m.diskAction (joinedSpan t)) (compressedVacuum r t).module.kernelClass
      ((spanAction m.diskAction (joinedSpanMap t rd)).kernel ≫ᶜ z) := by
  obtain ⟨_, _, _, _, p, q, w⟩ := h
  exact (RepresentsVacuum.isoOnRows_iff (joinedSpanMap t rd) (representsVacuum_compressedPoint r t)
      w).mpr
    (PreservesPoint.gather _ _
      (preserves_right_point r overture t rd q)
      (preserves_left_point r overture t rd p)
      (dk r overture (centralCuff t) (isotopic_centralCuff t) t.n_compresses).morita)

def ofPasteDiagram
    (z : Cap.CapModule m.diskAction rt)
    (h : PasteDiagram r rd.toCutTriple (r.cap t.leftEquator).vacuumModule.kernelClass
        (r.cap t.rightEquator).vacuumModule.kernelClass z.kernelClass) :
    ((compressedVacuum r t).compressionData overture).CapRestriction z :=
  (compressedVacuum r t).gluing overture rd z
    ((iso_on_paired_rows r overture t rd h).corner (cornerDiagram gluingSystem t overture))

variable {q : FilmEvaluation K m.diskAction}
    (C : SewingOperations m) (w : WestCharts t)

omit overture in

lemma cap_paste_diagram (s : Detection.SewnEvaluation q) (e : s.sewing = C.sewing) :
    PasteDiagram (C.sewingAction .lifted) (s.gluing.boundaryCuts a.cut).toCutTriple
      ((C.sewingAction .lifted).cap t.leftEquator).vacuumModule.kernelClass
      ((C.sewingAction .lifted).cap t.rightEquator).vacuumModule.kernelClass
      (s.westModule w).kernelClass := by
  rcases s with ⟨sew, tray, paste⟩
  cases show sew = C.sewing from e
  let s : Detection.SewnEvaluation q := ⟨_, tray, paste⟩
  erw [equator_point_eq (s.westernLeft w), equator_point_eq (s.westernRight w)]
  exact represents_composite (C.sewingAction .lifted) (s.west w)

def ofSewing (s : Detection.SewnEvaluation q) (e : s.sewing = C.sewing) :
    ((compressedVacuum (C.sewingAction .lifted) t).compressionData overture).CapRestriction
      (s.westModule w) :=
  ofPasteDiagram (C.sewingAction .lifted) overture t (s.gluing.boundaryCuts a.cut) _
    (cap_paste_diagram t C w s e)

end Western.Gluing

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western

def westernGluing :
    compressedPage.CapRestriction (Excision.sewingEvaluations.westModule
        Excision.westernProductCharts) :=
  Gluing.ofSewing (Excision.Phase.placementAction .lifted) Decomposition.compressedPages
    Excision.Pasting.sewingModel Excision.westernProductCharts Excision.sewingEvaluations rfl

end Western

end

end OAI.Geometry.ExoticSphere
