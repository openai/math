import OAI.CategoryTheory.DG.GraphBaseChange.PointedKernels
import OAI.Geometry.ExoticSphere.Excision.FlankingEmbeddings
import OAI.Geometry.ExoticSphere.Excision.SeamExcision
import OAI.Geometry.ExoticSphere.Excision.UnaryNaturality
import OAI.Geometry.Skein.Collar.GuidedPaths
import OAI.Geometry.Skein.OrderedChambers
import OAI.Geometry.Skein.SeamClosure

/-!
Compatible squares of unary embeddings transport the restricted Beck–Chevalley condition to chamber
comparisons.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.ChamberOverlap.UnaryOperation
open OAI.CategoryTheory.DG _root_.CategoryTheory OAI.CategoryTheory.DG.DGCat
open Skein.EnhancedSewing Skein.Collar Skein.SpatialAlgebra

variable {h : PhaseMode}
variable {a b c d : BoundaryColor h}

variable (F : GlobalDiagram h) (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat)

def activeUnary (p : UnaryOperation a b) : UnaryExpression a b where
  expression := p.operation.expression
  uses := p.operation.used_expression.trans p.full

theorem uno_factorThroughImage (p : UnaryOperation a b) : p.activeUnary.uno.embedding = p.place :=
  p.activeUnary.uno_e p.embeddingData (p.operation.has _)

theorem recording_compose (p : UnaryOperation a b) (q : UnaryOperation b c) :
    geometricArrow (p.compose q).activeUnary.expression =
      geometricArrow p.activeUnary.expression ≫ geometricArrow q.activeUnary.expression :=
  (geometricArrow_eq ..).mpr
    (q.film_after p.operation (geometricArrow p.activeUnary.expression).term rfl
        (geometricArrow p.activeUnary.expression).apart)

abbrev read (p : UnaryOperation a b) : E.obj ctx⟦a⟧ ⟶ E.obj ctx⟦b⟧ :=
  E.map p.activeUnary.erased

abbrev raw (p : UnaryOperation a b) := phasedUnary F p.activeUnary.uno

theorem read_refl (a : BoundaryColor h) :
    (refl a).read E = 𝟙 _ := by
  have h : termArrow (x := ctx⟦a⟧) (c := a) (refl a).activeUnary.expression.erase = 𝟙 _ :=
    (termArrow_eq ..).mpr (refl_erase a)
  simp only [read, h, E.map_id]

variable {F E} (S : ComparisonSpan F E)

abbrev comparisonMap (p : UnaryOperation a b) := S.pointDiagram.map p.activeUnary.active

theorem comparisonMap_compose (p : UnaryOperation a b) (q : UnaryOperation b c) :
    p.comparisonMap S ≫ q.comparisonMap S = (p.compose q).comparisonMap S := by
  rw [comparisonMap, comparisonMap, ← S.pointDiagram.map_comp, comparisonMap]
  simp only [recording_compose]

private abbrev out (a : BoundaryColor h) :
    S.pointDiagram.obj (geometricContext ctx⟦a⟧) ⟶ E.obj ctx⟦a⟧ :=
  S.classComparison.app _

private theorem out_we (a : BoundaryColor h) : MoritaEquivalence (out S a) :=
  DKEquivalence.morita (S.we_classComparison _)

private theorem comparisonMap_release (p : UnaryOperation a b) :
    p.comparisonMap S ≫ out S b = out S a ≫ p.read E := by
  refine (S.classComparison.natural p.activeUnary.active).trans ?_
  change _ ≫ E.map ((erase h).preservesSlots_raw.active p.activeUnary.active) = _
  simp only [erase_geometricArrow]

private theorem present_we (a : BoundaryColor h) : MoritaEquivalence (S.toGeometricFiber a) :=
  DKEquivalence.morita (S.we_present a)

include S in
theorem raw_restrictedBC (p : UnaryOperation a b) (q : UnaryOperation a c)
    (r : UnaryOperation b d) (s : UnaryOperation c d)
    (ep : p.place.comp r.place = q.place.comp s.place)
    (w : CommSq (p.raw F) (q.raw F) (r.raw F) (s.raw F))
    (h : RestrictedBC (p.read E) (q.read E) (r.read E) (s.read E)) :
    RestrictedBC (p.raw F) (q.raw F) (r.raw F) (s.raw F) := by
  have back :
      CommSq (p.comparisonMap S) (q.comparisonMap S) (r.comparisonMap S) (s.comparisonMap S) := ⟨by
    rw [comparisonMap_compose, comparisonMap_compose]
    exact congrArg (comparisonMap S) (ext_place (by rw [place_compose, place_compose, ep]))⟩
  have middle := (RestrictedBC.morita_iff back h.sq
    (out_we S _) (out_we S _) (out_we S _) (out_we S _)
    (comparisonMap_release S p) (comparisonMap_release S q) (comparisonMap_release S r) (comparisonMap_release S s)).mpr h
  exact (RestrictedBC.morita_iff back w
    (present_we S _) (present_we S _) (present_we S _) (present_we S _)
    (S.unaryExpression_present _) (S.unaryExpression_present _)
    (S.unaryExpression_present _) (S.unaryExpression_present _)).mp middle

end Excision.ChamberOverlap.UnaryOperation

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.ChamberOverlap
open _root_.CategoryTheory OAI.CategoryTheory.DG
open Skein.EnhancedSewing Skein.Collar Skein.SeamAction Skein.SeamGrammar Skein.SeamGrammar.Inset

variable {h : PhaseMode} {Y : Manifold.Collars.OrientedManifold 2} {w z : PhasedSite h}
variable {σ : Skein.EnhancedSewing.Seam w Y} {τ : Skein.EnhancedSewing.Seam z Y}
variable (c : σ.Split) (d : τ.Split)

abbrev colors := c.color (incidenceDiagramMarkingAssignment h Y)

def diagonalPlacement (p : SurfacePoints h Y) : UnaryOperation (c.cutColor p p) σ.ambient where
  operation := c.realizeClose p
  full := Set.eq_univ_of_forall (c.realizeClose_mem p)

theorem place_diagonalPlacement (p : SurfacePoints h Y) :
    (diagonalPlacement c p).place = c.join := by
  exact Manifold.Collars.OrientedEmbedding.ext_fun (c.realizeClose_leg p)

structure SeamChange where
  set : UnaryOperations (colors c) (colors d)
  exists_unaryComparison (p q) : set (.arrow p q) = UnaryOperation.refl _
  compatible : ∃ y b a, RespectsSeams set y b a

namespace SeamChange
variable {c d}
variable (P : SeamChange c d)

abbrev chamberOp (p q : SurfacePoints h Y) : UnaryOperation (c.cutColor p q) (d.cutColor p q) :=
  P.set (.bimodule p q)

abbrev ambientSeamMap : UnaryOperation σ.ambient τ.ambient :=
  P.set (.join trivial)

theorem natural : P.set.unaryFamily.Natural c.cutLabeling d.cutLabeling := by
  obtain ⟨_, _, _, k⟩ := P.compatible
  refine k.natural _ _ ?_
  intro m
  let u := Seam.Color.arrow (Seam.Generator.src m) (Seam.Generator.dst m)
  change substitute (a := ctx⟦colors c u⟧) (b := ctx⟦⟧) (c := colors d u)
    ((P.set (.arrow (Seam.Generator.src m) (Seam.Generator.dst m))).operation.erase)
    (termArrow _) = _
  erw [P.exists_unaryComparison, UnaryOperation.refl_erase, substitute_var]
  rfl

variable (E : SplitDiagram (TermContext (BoundaryColor h)) DGCat)

def transform : c.cutDiagram E ⟶ d.cutDiagram E :=
  P.natural.read E

theorem transform_app (e : (incidenceDiagram h Y).Color) :
    (P.transform E).app ctx⟦e⟧ = (P.set e).read E :=
  P.natural.read_one E e

private theorem read_diagonalPlacement (c : σ.Split) (p : (incidenceDiagram h Y).Node) :
    (diagonalPlacement c p).read E = (c.cutDiagram E).act (Seam.close p trivial) := by
  change _ = E.map (c.cutLabeling.preservesSlots.active (Seam.close p trivial).active)
  simp only [Seam.Split.cutLabeling, c.map_close]

variable {E}

private theorem weakEquivalence_end (p : (incidenceDiagram h Y).Node) :
    WeakEq ((P.transform E).app ctx⟦Seam.Color.arrow p p⟧) := by
  rw [P.transform_app, P.exists_unaryComparison, UnaryOperation.read_refl]
  exact WeakEq.id _

variable [BarGluing.HasBarGluing]

theorem read_restrictedBC (e : SatisfiesExcision E) (p : (incidenceDiagram h Y).Node) :
    RestrictedBC ((diagonalPlacement c p).read E) ((P.chamberOp p p).read E)
      (P.ambientSeamMap.read E) ((diagonalPlacement d p).read E) := by
  rw [read_diagonalPlacement, read_diagonalPlacement, chamberOp, ambientSeamMap, ← P.transform_app,
      ← P.transform_app]
  exact RestrictedBC.carry
    ⟨(P.transform E).natural _⟩
    (e.bc c p p) (e.bc d p p)
    (BarGluing.HasBarGluing.left_change (P.transform E)
      (e.segal.pull _) (e.segal.pull _) (e.rigid c) p p p (P.weakEquivalence_end p))
    ((P.transform E).natural _)

variable {F : Skein.SpatialAlgebra.GlobalDiagram h}

theorem raw_restrictedBC (e : SatisfiesExcision E) (S : ComparisonSpan F E) (p : SurfacePoints h Y)
    (ep : c.join.comp P.ambientSeamMap.place = (P.chamberOp p p).place.comp d.join)
    (w : CommSq ((diagonalPlacement c p).raw F) ((P.chamberOp p p).raw F)
      (P.ambientSeamMap.raw F) ((diagonalPlacement d p).raw F)) :
    RestrictedBC ((diagonalPlacement c p).raw F) ((P.chamberOp p p).raw F)
      (P.ambientSeamMap.raw F) ((diagonalPlacement d p).raw F) :=
  UnaryOperation.raw_restrictedBC S _ _ _ _
    (by rwa [place_diagonalPlacement, place_diagonalPlacement]) w (P.read_restrictedBC e p)

end SeamChange
end Excision.ChamberOverlap

end

end OAI.Geometry.ExoticSphere

/-! A carried-through seam in halls gives an `SeamChange` change of its canonical split. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.ChamberOverlap
open Manifold.Gluing Manifold.Cutting
open OAI.CategoryTheory.DG Manifold.Collars.InteriorCuts Skein.EnhancedSewing Skein.SeamAction
  Skein.SeamGrammar Skein.Collar Skein.PhasedTangle Skein.FramedFamily

variable (h : PhaseMode) {Y : Manifold.Collars.OrientedManifold 2}
  {M N : Manifold.Collars.OrientedManifold 3}

def seam (s : OrientedBicollar Y M) : Skein.EnhancedSewing.Seam (closedSite h M) Y where
  band := s.band
  proper := s.proper
  away := Set.disjoint_left.mpr (by
    rintro x _ ⟨⟨⟨⟩, _⟩, -⟩)

abbrev canonicalSplit (s : OrientedBicollar Y M) := (seam h s).canonical

theorem cutColor_zero_sideLabels (s : OrientedBicollar Y M) (u : Bool) :
    (((canonicalSplit h s).cutColor 0 0).boundaryData.sideLabels u) = 0 := by cases u <;> rfl

theorem ambient_sideLabels_zero (s : OrientedBicollar Y M) (u : Bool) :
    ((seam h s).ambient.boundaryData.sideLabels u) = 0 := by cases u <;> rfl

namespace CanonicalSplit
variable {s : OrientedBicollar Y M} {t : OrientedBicollar Y N}
  {j : Manifold.Collars.OrientedEmbedding M N}
variable (tack : s.Carries t j)

include tack in
theorem map_narrowBand (x : Y.X × Band) :
    j.f ((seam h s).narrowBand x) = (seam h t).narrowBand x :=
  congrArg (·.f (Prod.map id contractProfile.bandMap x)) tack

theorem face (b : Bool) (x : Y.X) (u : Band) :
    (mapComplement tack).f ((canonicalSplit h s).cutWindow.slot
      (Seam.Split.face (closedSite h M) b x, u)) =
      (canonicalSplit h t).cutWindow.slot (Seam.Split.face (closedSite h N) b x, u) := by
  apply (canonicalSplit h t).join.inj
  exact ((congrArg j.f ((canonicalSplit h s).join_face_slot b x u)).trans
    (map_narrowBand h tack _)).trans ((canonicalSplit h t).join_face_slot b x u).symm

def chamberMap (p q : SurfacePoints h Y) :
    CompatibleEmbedding ((canonicalSplit h s).cutColor p q)
      ((canonicalSplit h t).cutColor p q) where
  e := mapComplement tack
  f := id
  slot := by
    rintro ((x|x)|y) u
    · exact face h tack true x u
    · exact face h tack false x u
    · cases y
  anchor _ _ := id
  bij := Function.bijective_id
  map_boundary _ := localDiffeoAt_id
  feet _ _ := send_id _ _

def ambientSeamMap : CompatibleEmbedding (seam h s).ambient (seam h t).ambient where
  e := j
  f := id
  slot := by
    rintro (x|y) u
    · exact map_narrowBand h tack (x, u)
    · cases y
  anchor := by
    rintro (x|y) i
    · exact id
    · cases y
  bij := Function.bijective_id
  map_boundary _ := localDiffeoAt_id
  feet _ _ := send_id _ _

def set : UnaryOperations (colors (canonicalSplit h s)) (colors (canonicalSplit h t))
  | .arrow _ _ => .refl _
  | .bimodule p q => (chamberMap h tack p q).unaryOperation
  | .join _ => (ambientSeamMap h tack).unaryOperation

def mapCore : (seam h s).ambient.region.core → (seam h t).ambient.region.core :=
  fun x => ⟨_, (ambientSeamMap h tack).embeddingData.core x.2⟩

theorem respectsSeams : RespectsSeams (set h tack) id id (mapCore h tack) where
  slot := by
    intro c
    cases c with
    | arrow => intros; rfl
    | bimodule => exact fun b z u => face h tack b z u
    | join => exact fun _ z u => map_narrowBand h tack (z,u)
  aux := by rintro _ _ ⟨⟩
  core := by
    intro c x
    cases c with
    | arrow =>
      exact absurd ((canonicalSplit h s).admissible_of_core (incidenceDiagramMarkingAssignment h Y)
          x)
        SingleSeam.not_anchored
    | bimodule => rfl
    | join => rfl

def seamChange : SeamChange (canonicalSplit h s) (canonicalSplit h t) where
  set := set h tack
  exists_unaryComparison _ _ := rfl
  compatible := ⟨_, _, _, respectsSeams h tack⟩

theorem ambientSeamMap_place : (seamChange h tack).ambientSeamMap.place = j := rfl

theorem chamberOp_place (p q : SurfacePoints h Y) :
    ((seamChange h tack).chamberOp p q).place = mapComplement tack := rfl

end CanonicalSplit
end Excision.ChamberOverlap

end

end OAI.Geometry.ExoticSphere

/-! Carried seam `RestrictedBC`, on the stage. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.ChamberOverlap
open OAI.CategoryTheory.DG _root_.CategoryTheory
open Manifold.Collars.InteriorCuts Skein.EnhancedSewing Skein.Collar Skein.SpatialAlgebra
  Skein.SeamGrammar Skein.PhasedTangle

variable {h : PhaseMode}
variable {a b : BoundaryColor h}

def Clean (a : BoundaryColor h) (x : PhasedTangle a.site) : Prop :=
  ∃ h : a.Flat, (ClosedExpression.vac a h).wire = x

theorem clean_of_zero (a : BoundaryColor h) (x : PhasedTangle a.site)
    (h : ∀ s, a.boundaryData.sideLabels s = 0)
    (k : (basedTangleEquiv _ x).field = 0) :
    Clean a x :=
  ⟨(h _).trans (h _).symm, ClosedExpression.wire_vac_zero a _ (h _) x k⟩

namespace UnaryOperation

theorem vac (p : UnaryOperation a b) (ha : a.Flat) (hb : b.Flat) :
    p.activeUnary.act (ClosedExpression.vac a ha) = ClosedExpression.vac b hb := by
  apply Expression.Vacuum.unique _ (ClosedExpression.vacuum_vac b hb)
  apply Expression.Vacuum.placement
  intro i
  obtain rfl := Subsingleton.elim (α := Fin 1) i 0
  exact ClosedExpression.vacuum_vac a ha

theorem uno_clean (p : UnaryOperation a b) {x : PhasedTangle a.site} {y : PhasedTangle b.site}
    (cx : Clean a x) (cy : Clean b y) : p.activeUnary.uno.obj x = y := by
  obtain ⟨ha, rfl⟩ := cx
  obtain ⟨hb, rfl⟩ := cy
  rw [← p.activeUnary.act_wire, p.vac ha hb]

theorem raw_eq (F : GlobalDiagram h) (p : UnaryOperation a b) {x : PhasedTangle a.site}
    {y : PhasedTangle b.site}
    (cx : Clean a x) (cy : Clean b y) (u : UnaryOp a.site b.site)
    (e : p.place = u.embedding) (k : u.obj x = y) :
    p.raw F = Skein.SpatialAlgebra.phasedUnary F u :=
  congrArg (Skein.SpatialAlgebra.phasedUnary F) (phasedUnary_span
      (congrArg Manifold.Collars.OrientedEmbedding.f (p.uno_factorThroughImage.trans e))
    x ((p.uno_clean cx cy).trans k.symm))

end UnaryOperation

abbrev strictPlacement (F : GlobalDiagram h) (M N : Manifold.Collars.CollaredPiece 2)
    (f : Manifold.Collars.OrientedEmbedding M.inside N.inside) :=
  Skein.SpatialAlgebra.phasedUnary F (emptyInsertions.one h M N f)

variable {Y : Manifold.Collars.OrientedManifold 2} {M N : Manifold.Collars.OrientedManifold 3}
variable (F : GlobalDiagram h)

namespace CanonicalSplit

theorem clean_empty_cutColor (s : OrientedBicollar Y M) :
    Clean ((canonicalSplit h s).cutColor 0 0) (emptyTangle (M := (canonicalSplit h s).cutPiece)) :=
  clean_of_zero _ _ (cutColor_zero_sideLabels h s) rfl

theorem ambient_empty_clean (s : OrientedBicollar Y M) :
    Clean (seam h s).ambient (emptyTangle (M := M.withoutBoundary)) :=
  clean_of_zero _ _ (ambient_sideLabels_zero h s) rfl

theorem diagonalPlacement_raw (s : OrientedBicollar Y M) :
    (diagonalPlacement (canonicalSplit h s) 0).raw F =
      strictPlacement F (canonicalSplit h s).cutPiece M.withoutBoundary s.join :=
  UnaryOperation.raw_eq F _ (clean_empty_cutColor _) (ambient_empty_clean _) _
    (place_diagonalPlacement (canonicalSplit h s) 0)
    (emptyInsertions.unary_empty h (canonicalSplit h s).cutPiece M.withoutBoundary s.join)

variable {s : OrientedBicollar Y M} {t : OrientedBicollar Y N}
  {j : Manifold.Collars.OrientedEmbedding M N}
variable (tack : s.Carries t j)

theorem chamberOp_raw :
    ((seamChange h tack).chamberOp 0 0).raw F =
      strictPlacement F (canonicalSplit h s).cutPiece (canonicalSplit h t).cutPiece
        (mapComplement tack) :=
  UnaryOperation.raw_eq F _ (clean_empty_cutColor _) (clean_empty_cutColor _) _
    (chamberOp_place h tack 0 0)
    (emptyInsertions.unary_empty h (canonicalSplit h s).cutPiece (canonicalSplit h t).cutPiece
        (mapComplement tack))

theorem ambientSeamMap_raw :
    (seamChange h tack).ambientSeamMap.raw F = strictPlacement F M.withoutBoundary N.withoutBoundary j :=
  UnaryOperation.raw_eq F _ (ambient_empty_clean _) (ambient_empty_clean _) _
    (ambientSeamMap_place h tack)
    (emptyInsertions.unary_empty h M.withoutBoundary N.withoutBoundary j)

variable {F} {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}

theorem restrictedBC [BarGluing.HasBarGluing] (S : ComparisonSpan F E) (e : SatisfiesExcision E)
    (w : CommSq (strictPlacement F (canonicalSplit h s).cutPiece M.withoutBoundary s.join)
      (strictPlacement F (canonicalSplit h s).cutPiece (canonicalSplit h t).cutPiece
          (mapComplement tack))
      (strictPlacement F M.withoutBoundary N.withoutBoundary j) (strictPlacement F (canonicalSplit h t).cutPiece N.withoutBoundary t.join)) :
    RestrictedBC (strictPlacement F (canonicalSplit h s).cutPiece M.withoutBoundary s.join)
      (strictPlacement F (canonicalSplit h s).cutPiece (canonicalSplit h t).cutPiece
          (mapComplement tack))
      (strictPlacement F M.withoutBoundary N.withoutBoundary j)
        (strictPlacement F (canonicalSplit h t).cutPiece N.withoutBoundary t.join) := by
  rw [← diagonalPlacement_raw, ← diagonalPlacement_raw, ← chamberOp_raw, ← ambientSeamMap_raw _ tack] at w ⊢
  exact (seamChange h tack).raw_restrictedBC e S _ rfl w

end CanonicalSplit
end Excision.ChamberOverlap

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.ChamberOverlap
open _root_.CategoryTheory OAI.CategoryTheory.DG OAI.CategoryTheory.DG.DGCat
  OAI.CategoryTheory.BigradedDG.Morita.Pointed
  OAI.CategoryTheory.BigradedDG.Morita.Pointed.PointedFunctor

section middle

variable {X Y U Z W M : PointedCategory}

lemma ff_strict_iff (X Y : PointedCategory) (f : X.dgc ⟶ Y.dgc) (h : f.obj X.basepoint =
      Y.basepoint) :
    (strict X Y f h).FullyFaithful ↔ DGCat.QuasiFullyFaithful f := by
  rw [strict, fullyFaithful_of]
  exact (qff_iff_quasiFunctor f).symm

lemma gen_strict_iff (X Y : PointedCategory) (f : X.dgc ⟶ Y.dgc) (h : f.obj X.basepoint =
      Y.basepoint) :
    (strict X Y f h).Generates ↔ SplitGenerates f :=
  generates_of_represents _ _ (represents_strict f h)

lemma morita_strict_iff (X Y : PointedCategory) (f : X.dgc ⟶ Y.dgc)
    (h : f.obj X.basepoint = Y.basepoint) :
    (strict X Y f h).IsMoritaEquivalence ↔ DGCat.MoritaEquivalence f := by
  have ff := ff_strict_iff X Y f h
  have gen := gen_strict_iff X Y f h
  exact ⟨fun e => ⟨ff.mp e.fullyFaithful, gen.mp e.generates⟩,
    fun e => ⟨ff.mpr e.1, gen.mpr e.2⟩⟩

private lemma restricted [BarBaseChange] (Y' W' : PointedCategory)
    {a : X.dgc ⟶ Y.dgc} {c : Y.dgc ⟶ W.dgc}
    {i : Y.dgc ⟶ U.dgc} {j : U.dgc ⟶ M.dgc} {k : W.dgc ⟶ M.dgc}
    (ha : a.obj X.basepoint = Y.basepoint) (hc : c.obj Y.basepoint = W.basepoint)
    (hi : i.obj Y.basepoint = U.basepoint) (hj : j.obj U.basepoint = M.basepoint)
      (hk : k.obj W.basepoint = M.basepoint)
    {a' : X.dgc ⟶ Y'.dgc} {y : Y'.dgc ⟶ Y.dgc}
    {c' : Y'.dgc ⟶ W'.dgc} {w : W'.dgc ⟶ W.dgc}
    (ga' : SplitGenerates a') (fy : DGCat.QuasiFullyFaithful y) (fw : DGCat.QuasiFullyFaithful w)
    (ea : a' ≫ y = a)
    (ec : c' ≫ w = y ≫ c)
    (bc : BeckChevalley (y ≫ i) c' j (w ≫ k))
    (ha' : a'.obj X.basepoint = Y'.basepoint) (hc' : c'.obj Y'.basepoint = W'.basepoint)
    (hy : y.obj Y'.basepoint = Y.basepoint) (hw : w.obj W'.basepoint = W.basepoint) :
    RestrictedComparison (strict X Y a ha) (strict Y W c hc)
      (strict Y U i hi) (strict U M j hj) (strict W M k hk) := by
  refine restrictedComparison_restricted
    ((gen_strict_iff X Y' _ ha').mpr ga')
    ((ff_strict_iff Y' Y _ hy).mpr fy)
    ((ff_strict_iff W' W _ hw).mpr fw)
    (c' := strict Y' W' _ hc') ?_ ?_ ?_
  · rw [← strict_comp]
    exact strict_congr ea
  · rw [← strict_comp, ← strict_comp]
    exact strict_congr ec
  · rw [← strict_comp, ← strict_comp]
    exact bc.pointed ..

private lemma middle_restrictedComparison [BarBaseChange] (X Y Z W U M : PointedCategory)
    {a : X.dgc ⟶ Y.dgc} {b : X.dgc ⟶ Z.dgc}
    {c : Y.dgc ⟶ W.dgc} {d : Z.dgc ⟶ W.dgc}
    {i : Y.dgc ⟶ U.dgc} {j : U.dgc ⟶ M.dgc} {k : W.dgc ⟶ M.dgc}
    (ha : a.obj X.basepoint = Y.basepoint) (hc : c.obj Y.basepoint = W.basepoint)
      (hd : d.obj Z.basepoint = W.basepoint)
    (hi : i.obj Y.basepoint = U.basepoint) (hj : j.obj U.basepoint = M.basepoint)
      (hk : k.obj W.basepoint = M.basepoint)
    {e : a ≫ c = b ≫ d}
    (bc : BeckChevalley (incl a ≫ i) (imageMap e) j (incl d ≫ k)) :
    RestrictedComparison (strict X Y a ha) (strict Y W c hc)
      (strict Y U i hi) (strict U M j hj) (strict W M k hk) :=
  restricted ⟨(FullImage a).bundled, (factorThroughImage a).obj X.basepoint⟩
    ⟨(FullImage d).bundled, (factorThroughImage d).obj Z.basepoint⟩
    ha hc hi hj hk
    (fills_factorThroughImage a) (ff_incl a) (ff_incl d) (factorThroughImage_incl a)
      (imageMap_incl e) bc
    rfl (Subtype.ext <| (congrArg c.obj ha).trans (hc.trans hd.symm)) ha hd

end middle

open Manifold.Collars.InteriorCuts Skein.EnhancedSewing

set_option genInjectivity false in
structure PlacementAction (R : PhasedCategories) (h : PhaseMode) where
  placementMap (M N : Manifold.Collars.CollaredPiece 2) (p : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    (pointedCategory R h M).dgc ⟶ (pointedCategory R h N).dgc
  refl (M) : placementMap M M (.refl _) = 𝟙 _
  comp (M N P) (f g) : placementMap M N f ≫ placementMap N P g = placementMap M P (f.comp g)
  vac (M N p) : (placementMap M N p).obj (pointedCategory R h M).basepoint = (pointedCategory R h N).basepoint
  pushforward_eq (M N p) :
    pushforward R h M N p = strict _ _ (placementMap M N p) (vac M N p)

namespace PlacementAction
variable {R : PhasedCategories} {h : PhaseMode} (C : PlacementAction R h)

abbrev diagram : ChamberDiagram where
  body M := (pointedCategory R h M).dgc
  placementMap := C.placementMap
  refl := C.refl
  comp := C.comp

lemma invertsCompressions
    (hypothesis : ∀ M N p, Manifold.Collars.OrientedEmbedding.Compresses p →
        (pushforward R h M N p).IsMoritaEquivalence) :
    C.diagram.InvertsCompressions := by
  intro M N p hp
  have e := hypothesis M N p hp
  rw [C.pushforward_eq, morita_strict_iff] at e
  exact e

lemma overlapLaws [BarBaseChange] (ready : C.diagram.ExcisionLaws) : OverlapLaws R h where
  cylinderCover_baseChange P M L := by
    rw [C.pushforward_eq, C.pushforward_eq, C.pushforward_eq, C.pushforward_eq]
    exact BeckChevalley.pointed
      (ready.biBC_flanking L.X.withoutBoundary P.cylinder P.cylinder M L.cutSquare L.comm).fst _ _ _ _
  cylinderGluing_comparison {P Y c b} M T := by
    rw [C.pushforward_eq, C.pushforward_eq, C.pushforward_eq, C.pushforward_eq, C.pushforward_eq]
    exact middle_restrictedComparison _ _ (pointedCategory R h P.cylinder) _ _ _
      _ _ (C.vac P.cylinder T.V.withoutBoundary T.zv) _ _ _
      (ready.middle T.X.withoutBoundary b.R.withoutBoundary P.cylinder P.cylinder T.V.withoutBoundary M
        T.complementCompression T.upper_comm T.cutSquare T.lower_comm.symm).fst

end PlacementAction
end Excision.ChamberOverlap

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.ChamberOverlap
open _root_.CategoryTheory OAI.CategoryTheory.DG
open Manifold.Collars.InteriorCuts Skein.EnhancedSewing

lemma ChamberDiagram.lower_restrictedBC (F : ChamberDiagram)
    (X U Z M : Manifold.Collars.CollaredPiece 2)
    {a : Manifold.Collars.OrientedEmbedding X.inside U.inside}
      {b : Manifold.Collars.OrientedEmbedding X.inside Z.inside}
    {c : Manifold.Collars.OrientedEmbedding U.inside M.inside}
      {d : Manifold.Collars.OrientedEmbedding Z.inside M.inside}
    (e : a.comp c = b.comp d)
    (w : RestrictedBC (F.placementMap X U a) (F.placementMap X Z b) (F.placementMap U M c)
        (F.placementMap Z M d)) :
    RestrictedBC (F.placementMapWithoutBoundary a) (F.placementMapWithoutBoundary b) (F.placementMapWithoutBoundary c) (F.placementMapWithoutBoundary d) :=
  (RestrictedBC.morita_iff w.sq
    (F.square X.inside.withoutBoundary U.inside.withoutBoundary Z.inside.withoutBoundary
        M.inside.withoutBoundary e)
    (F.interiorInclusion_we X) (F.interiorInclusion_we U) (F.interiorInclusion_we Z)
      (F.interiorInclusion_we M)
    (F.interiorInclusion_nat ..) (F.interiorInclusion_nat ..) (F.interiorInclusion_nat ..) (F.interiorInclusion_nat ..)).mp w

open OAI.CategoryTheory.BigradedDG.Morita.Pointed Skein.Collar Skein.SpatialAlgebra
  Skein.VacuumPlacement Skein.SeamGrammar

variable {S : PhasePair} (R : S.Reflection)

def placementAction (h : PhaseMode) : PlacementAction R.diskAction h where
  placementMap := (S.disjointPlacements h).placementMap
  refl := (S.disjointPlacements h).refl
  comp := (S.disjointPlacements h).comp
  vac M N p := R.diskAction.emptyBoundaryOps.unary_empty h M N p
  pushforward_eq _ _ _ := rfl

variable [BarGluing.HasBarGluing] {h : PhaseMode}
  {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
variable (P : ComparisonSpan (S.globalDiagram h) E) (e : SatisfiesExcision E)
include P e

lemma through : (S.disjointPlacements h).PreservesSeams := by
  intro Y M N s t j tack
  apply (S.disjointPlacements h).lower_restrictedBC (canonicalSplit h s).cutPiece M.withoutBoundary
    (canonicalSplit h t).cutPiece N.withoutBoundary
    (mapComplement_join tack).symm
  exact CanonicalSplit.restrictedBC tack P e
    ((S.disjointPlacements h).square (canonicalSplit h s).cutPiece M.withoutBoundary (canonicalSplit h t).cutPiece N.withoutBoundary (mapComplement_join tack).symm)

variable (k : S.Covered) (D : CategoryAction R.diskAction h)
include k D

lemma excisionLaws : (S.disjointPlacements h).ExcisionLaws where
  through := through P e
  invertsCompressions := (placementAction R h).invertsCompressions
    (fun M N p hp => (pushforward_iso_of_compresses D M N p hp).morita)
  monoidalExtension := ⟨S.ability k h⟩

lemma overlapLaws [BarBaseChange] : OverlapLaws R.diskAction h :=
  (placementAction R h).overlapLaws (excisionLaws R P e k D)

end Excision.ChamberOverlap

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Excision.ChamberOverlap
open Manifold.Collars.InteriorCuts Skein.EnhancedSewing OAI.CategoryTheory.BigradedDG.Morita.Pointed
  OAI.CategoryTheory.DG Skein.VacuumPlacement

lemma PlacementAction.flankingBC [BarBaseChange] {R : PhasedCategories} {h : PhaseMode}
    (C : PlacementAction R h) (r : C.diagram.ExcisionLaws)
    (D : CategoryAction R h) :
    FlankingBC R h := by
  intro Y M U V s p q pq
  obtain ⟨d, w⟩ := flanking_overlap s p q pq
  have e : pushforward R h V M (s.east.comp (d.place 1)) = pushforward R h V M s.east := by
    rw [pushforward_comp D V M M, ← pushforward_isotopic D M M (isotopic_of_ambientIsotopy d),
      pushforward_id D, PointedFunctor.compose_unit]
  rw [← e, C.pushforward_eq, C.pushforward_eq, C.pushforward_eq, C.pushforward_eq]
  exact BeckChevalley.pointed (r.biBC_flanking Y.cylinder V U M w.cutSquare w.comm).fst _ _ _ _

open Skein.Collar Skein.SpatialAlgebra Skein.SeamGrammar

lemma flankingBC [BarGluing.HasBarGluing] [BarBaseChange] {h : PhaseMode} {S : PhasePair}
    (R : S.Reflection)
    {E : SplitDiagram (TermContext (BoundaryColor h)) DGCat}
    (P : ComparisonSpan (S.globalDiagram h) E) (e : SatisfiesExcision E)
    (k : S.Covered) (D : CategoryAction R.diskAction h) :
    FlankingBC R.diskAction h :=
  (placementAction R h).flankingBC (excisionLaws R P e k D) D

end Excision.ChamberOverlap

end

end OAI.Geometry.ExoticSphere
