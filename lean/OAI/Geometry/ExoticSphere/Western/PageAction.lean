import OAI.CategoryTheory.DG.KernelCorrespondence.Extension
import OAI.Geometry.ExoticSphere.Pages.BindingBound
import OAI.Geometry.ExoticSphere.Western.CompressedPage
import OAI.Geometry.ExoticSphere.Western.IntersectionBound
import OAI.Geometry.ExoticSphere.Western.LinkPlacements

/-!
The diagonal pairing realizes the four-cuff action and compares the resulting framed links with the
western page charts.
-/

/-! Standard reduction in vacuum-marked arrows. -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Western.PageAction
open Compression OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Excision.ChamberOverlap
  Skein.VacuumPlacement OAI.CategoryTheory.BigradedDG.Morita.Pointed
open Skein.SeamAction Decomposition Skein.EnhancedSewing Pages

section

variable (R : PhasedCategories) (c : Gluing)

def CompatibleWithTransport : Prop :=
  ∀ {Y Y' : Manifold.Collars.OrientedManifold 2} {M : Manifold.Collars.OrientedBody
      Y.toOpenManifold} {h} {P : BoundaryPiece Y}
    {M' : Manifold.Collars.OrientedBody Y'.toOpenManifold} {h'} {P' : BoundaryPiece Y'}
    {S : Cutting (BoundaryPiece.ofEast M h) P} {T : Cutting (BoundaryPiece.ofEast M' h') P'}
    {k : Manifold.Collars.OrientedEmbedding Y Y'} (w : CutEmbedding k S T) (x y),
    ∃ x' y', (pagePushforward R w.west).Represents x x' ∧ (pagePushforward R w.east).Represents y y' ∧
      (spanAction R w).Represents (c.join S.split 0 x.minus y)
        (c.join T.split 0 x'.minus y')

lemma CompatibleWithTransport.send {R c}
    {Y Y' : Manifold.Collars.OrientedManifold 2} {M : Manifold.Collars.OrientedBody
        Y.toOpenManifold} {h} {P : BoundaryPiece Y}
    {M' : Manifold.Collars.OrientedBody Y'.toOpenManifold} {h'} {P' : BoundaryPiece Y'}
    {S : Cutting (BoundaryPiece.ofEast M h) P} {T : Cutting (BoundaryPiece.ofEast M' h') P'}
    {k : Manifold.Collars.OrientedEmbedding Y Y'} (u : CompatibleWithTransport R c)
    (w : CutEmbedding k S T) {x x' y y'}
    (a : (pagePushforward R w.west).Represents x x') (b : (pagePushforward R w.east).Represents y y') :
    (spanAction R w).Represents (c.join S.split 0 x.minus y)
      (c.join T.split 0 x'.minus y') := by
  obtain ⟨z, t, i, j, p⟩ := u w x y
  let f := (pagePushforward R w.west).op.tensor (pagePushforward R w.east)
  let g :=
    EnhancedSewing.Corner.gluedInclusion c T.split (.allLabels R .lifted M')
      (.allLabels R .lifted P'.cell)
  have ok {l n} (a : (pagePushforward R w.west).Represents x l)
      (b : (pagePushforward R w.east).Represents y n) :
      (f ≫ᵥ g).Represents (x, y) (c.join T.split 0 l.minus n) :=
    PointedFunctor.represents_compose (PointedFunctor.represents_tensor ((PointedFunctor.represents_op ..).mpr a) b)
      (EnhancedSewing.Corner.gluedInclusion_obj c T.split (.allLabels R .lifted M') (.allLabels R .lifted P'.cell) _)
  exact p.change_right ((ok i j).iso (ok a b))

end

variable {r : HeightSplitting} {p : SeamDecomposition r} {o : WestComplement p} {a : WestPages o}
    (t : CompressedPages a)

def centralSpan : Cutting (centralPage t) (centralPage t) :=
  Cutting.standard ..

def spanMap : CutEmbedding (.refl _) (centralSpan t) (joinedSpan t) :=
  .glue _ _ (leftPageEmbedding t) (rightPageEmbedding t)

abbrev pageCategory {H : Morita.PerfectHulls} {R : PhasedCategories} (s : Page H R) :=
  atObject s.generatorCategory s.empty

abbrev bindingCorner {H : Morita.PerfectHulls} {R : PhasedCategories} {s : Page H R}
    (b : s.CornerData) :=
  atObject b.corner s.vacuumPair

variable {H : Morita.PerfectHulls} {R : PhasedCategories} {c : Gluing}

def ExtendsVacuum (D : CategoryAction R .lifted) (m : CompressedVacuum R c t)
    (d : KernelClass (spanCategory R (centralSpan t)) atObjectUnit) : Prop :=
  ∀ {A : PointedCategory} (P : EnhancedSewing.Corner.PieceLabels R .lifted t.D.cell A)
    (s : EnhancedSewing.Corner.Presentation c (centralSpan t).split P P),
    P.inclusion.Generates →
    (cornerDiagram c t D).inclusion.kernel ≫ᶜ (spanAction R (spanMap t)).rightAdjoint ≫ᶜ
      s.inclusion.rightAdjoint ≫ᶜ s.inclusion.kernel ≫ᶜ d =
    (cornerDiagram c t D).inclusion.kernel ≫ᶜ m.module.kernelClass

lemma extend_vacuum {D : CategoryAction R .lifted} {m : CompressedVacuum R c t}
    {d : KernelClass (spanCategory R (centralSpan t)) atObjectUnit}
    (up : (spanAction R (spanMap t)).rightAdjoint ≫ᶜ d = m.module.kernelClass)
    (safe : ∀ {v : KernelClass (spanCategory R (centralSpan t)) atObjectUnit},
      IsoOnRows (region R c (centralSpan t).split) v d →
      IsoOnRows (region R c (joinedSpan t).split)
        ((spanAction R (spanMap t)).rightAdjoint ≫ᶜ v) ((spanAction R (spanMap t)).rightAdjoint ≫ᶜ d)) :
    ExtendsVacuum t D m d := by
  intro _ _ s gen
  rw [← up]
  exact (safe (isoOnRows_corner s gen gen d)).corner (cornerDiagram c t D)

variable {t} {s : Page H R}

/-- A reading of the binding corner at an actual double split, D-span or otherwise. -/
structure BindingComparison (c : Gluing) {Y : Manifold.Collars.OrientedManifold 2}
    {M : Manifold.Collars.OrientedBody Y.toOpenManifold} {h}
    (S : Cutting (BoundaryPiece.ofEast M h) (BoundaryPiece.ofEast M h))
    (b : s.CornerData)
    (e : Manifold.Collars.OrientedEmbedding s.surface.cylinder.inside M.toPiece.inside)
    (d : KernelClass (spanCategory R S) atObjectUnit) where
  pageInclusion : PointedFunctor (PageAction.pageCategory s) (positiveCategory R (BoundaryPiece.ofEast M h))
  generates : pageInclusion.Generates
  marks (i) : pageInclusion.Represents i ((R.emptyBoundaryOps.one .lifted _ _ e).obj (s.tangle i))
  bindingInclusion : PointedFunctor (bindingCorner b) (spanCategory R S)
  fullyFaithful : bindingInclusion.FullyFaithful
  sends (x : s.LabelPair) :
    bindingInclusion.Represents x (c.join S.split 0 ((R.emptyBoundaryOps.one .lifted _ _ e).obj (s.tangle x.1)).minus
      ((R.emptyBoundaryOps.one .lifted _ _ e).obj (s.tangle x.2)))
  diagonal_eq : b.diagonal.kernelClass = bindingInclusion.kernel ≫ᶜ d

private lemma composite_sends (D : CategoryAction R .lifted)
    (M N K : Manifold.Collars.CollaredPiece 2)
    (e : Manifold.Collars.OrientedEmbedding M.inside N.inside)
    (l : Manifold.Collars.OrientedEmbedding N.inside K.inside) (x) :
    (pushforward R .lifted N K l).Represents
      ((R.emptyBoundaryOps.one .lifted M N e).obj x)
      ((R.emptyBoundaryOps.one .lifted M K (e.comp l)).obj x) := by
  have t := pushforward_sends R .lifted M N e x
  apply t.compose_iff.mp
  rw [← PointedFunctor.kernel_compose, ←pushforward_comp D]
  exact pushforward_sends ..

private lemma onto_whole
    {Y Y' : Manifold.Collars.OrientedManifold 2} {P : BoundaryPiece Y} {Q : BoundaryPiece Y'}
      {k : Manifold.Collars.OrientedEmbedding Y Y'}
    (S : Cutting P P) (T : Cutting Q Q) (l : PieceEmbedding k P Q)
    (hk : Function.Surjective k.f) (hl : Function.Surjective l.place.f) :
    Function.Surjective (CutEmbeddingAt.glue S T l l).place.f := by
  let w := CutEmbeddingAt.glue S T l l
  intro z
  rcases T.cover z with ⟨y,rfl⟩|⟨b,x,rfl⟩
  · obtain ⟨a, rfl⟩ := hk y
    exact ⟨_, w.heart a⟩
  cases b
  · obtain ⟨t, rfl⟩ := hl x
    exact ⟨_, w.left t⟩
  · obtain ⟨t, rfl⟩ := hl x
    exact ⟨_, w.right t⟩

variable {b : s.CornerData}
namespace BindingComparison

section
variable {Y Y' : Manifold.Collars.OrientedManifold 2}
  {M : Manifold.Collars.OrientedBody Y.toOpenManifold} {h}
    {N : Manifold.Collars.OrientedBody Y'.toOpenManifold} {h'}
    {S : Cutting (BoundaryPiece.ofEast M h) (BoundaryPiece.ofEast M h)}
    {T : Cutting (BoundaryPiece.ofEast N h') (BoundaryPiece.ofEast N h')}
    {e : Manifold.Collars.OrientedEmbedding s.surface.cylinder.inside M.toPiece.inside}
    {d : KernelClass (spanCategory R S) atObjectUnit} {d' : KernelClass
        (spanCategory R T) atObjectUnit}
    (x : BindingComparison c S b e d)

def pieceLabels : EnhancedSewing.Corner.PieceLabels R .lifted M (PageAction.pageCategory s) where
  inclusion := x.pageInclusion
  obj i := (R.emptyBoundaryOps.one .lifted _ _ e).obj (s.tangle i)
  inclusion_obj := x.marks
  obj_vacuum := by rw [show s.tangle (PageAction.pageCategory s).basepoint = emptyTangle from s.empty_eq_vacuum,R.emptyBoundaryOps.unary_empty]

def cornerDiagram : EnhancedSewing.Corner.Presentation c S.split x.pieceLabels x.pieceLabels where
  category := b.corner
  inclusion := x.bindingInclusion
  fullyFaithful := x.fullyFaithful
  inclusion_obj := x.sends

lemma pieceLabels_generate : x.pieceLabels.inclusion.Generates :=
  x.generates

def slide (D : CategoryAction R .lifted) (u : CompatibleWithTransport R c)
    {k : Manifold.Collars.OrientedEmbedding Y Y'} (l : PieceEmbedding k (BoundaryPiece.ofEast M h)
        (BoundaryPiece.ofEast N h'))
    (hk : Function.Surjective k.f) (hl : Function.Surjective l.place.f)
    (matchFace :
      x.cornerDiagram.inclusion.kernel ≫ᶜ d =
      x.cornerDiagram.inclusion.kernel ≫ᶜ (spanAction R (.glue S T l l)).kernel ≫ᶜ d') :
    BindingComparison c T b (e.comp l.place) d' where
  pageInclusion := x.pageInclusion ≫ᵥ pagePushforward R l
  generates := x.generates.compose
    (pushforward_onto D M.toPiece N.toPiece hl).morita.generates
  marks i := PointedFunctor.represents_compose (x.marks i)
    (composite_sends D s.surface.cylinder M.toPiece N.toPiece e l.place _)
  bindingInclusion := x.bindingInclusion ≫ᵥ spanAction R (.glue S T l l)
  fullyFaithful := x.fullyFaithful.compose
    (pushforward_onto D S.whole.withoutBoundary T.whole.withoutBoundary (onto_whole S T l hk hl)).fullyFaithful
  sends z :=
    PointedFunctor.represents_compose (x.sends z)
      (u.send (.glue S T l l)
        (composite_sends D s.surface.cylinder M.toPiece N.toPiece e l.place (s.tangle z.1))
        (composite_sends D s.surface.cylinder M.toPiece N.toPiece e l.place (s.tangle z.2)))
  diagonal_eq := by
    rw [x.diagonal_eq, PointedFunctor.kernel_compose, KernelClass.assoc]
    exact matchFace

end

variable {d : KernelClass (spanCategory R (centralSpan t)) atObjectUnit}
  {e : Cap.AnnulusInclusion t s}
  (x : BindingComparison c (centralSpan t) b e d)
  (D : CategoryAction R .lifted) (u : CompatibleWithTransport R c)

include x D u

private lemma exists_corner_map :
    ∃ F : Morita.QuasiFunctor b.corner (Cap.PairSubcategory R c t) (Cap.labelPair t e),
      PointedFunctor.of (bindingCorner b) (pageCorner R c t) F (Cap.printPair_eq_vacuum _) ≫ᵥ
        (Compression.cornerDiagram c t D).inclusion =
        x.bindingInclusion ≫ᵥ spanAction R (spanMap t) := by
  refine (Compression.cornerDiagram c t D).fullyFaithful.arrowLift (X := bindingCorner b)
    (f := Cap.labelPair t e) _ (Cap.printPair_eq_vacuum _)
    (fun z => ⟨_, (Compression.cornerDiagram c t D).inclusion_obj _, ?_⟩)
  refine PointedFunctor.represents_compose (x.sends z) (u.send (spanMap t) ?_ ?_)
  · have : pagePushforward R (spanMap t).west = pushforward R .lifted t.D t.P.toPiece t.i.inside :=
      (pushforward_isotopic D _ _ (isotopic_leftPageEmbedding t)).symm
    erw [this]
    exact pushforward_sends ..
  · have : pagePushforward R (spanMap t).east = pushforward R .lifted t.D t.Q.toPiece t.j.inside :=
      (pushforward_isotopic D _ _ (isotopic_rightPageEmbedding t)).symm
    erw [this]
    exact pushforward_sends ..

omit x D u in
private lemma extend {A B C E : PointedCategory}
    (s : PointedFunctor A C) (t : PointedFunctor B E) (k : PointedFunctor A B)
      (g : PointedFunctor C E)
    (d : KernelClass C atObjectUnit) (m : KernelClass E atObjectUnit)
    (eq : k ≫ᵥ t = s ≫ᵥ g) (ff : t.FullyFaithful)
    (h : t.kernel ≫ᶜ g.rightAdjoint ≫ᶜ s.rightAdjoint ≫ᶜ s.kernel ≫ᶜ d = t.kernel ≫ᶜ m) :
    k.rightAdjoint ≫ᶜ s.kernel ≫ᶜ d = t.kernel ≫ᶜ m := by
  rw [←h, ←KernelClass.assoc g.rightAdjoint, ←PointedFunctor.rightAdjoint_compose, ←eq,
      PointedFunctor.rightAdjoint_compose,
    KernelClass.assoc, ←KernelClass.assoc t.kernel, ff.kernel_rightAdjoint, KernelClass.unit_compose]

omit u in
private lemma page_identification {m : CompressedVacuum R c t}
    (h : ExtendsVacuum t D m d)
    (F : Morita.QuasiFunctor b.corner (Cap.PairSubcategory R c t) (Cap.labelPair t e))
    (eq :
      PointedFunctor.of (bindingCorner b) (pageCorner R c t) F (Cap.printPair_eq_vacuum _) ≫ᵥ
        (Compression.cornerDiagram c t D).inclusion =
      x.bindingInclusion ≫ᵥ spanAction R (spanMap t)) :
    Nonempty (Morita.PointedEquivalence ((F.rightAdjointData.atEq _ _
            (Cap.printPair_eq_vacuum _)).comp b.diagonal) (m.restrictedModule D)) := by
  rw [← KernelClass.eq_iff, KernelClass.comp_eq, x.diagonal_eq, m.restriction_eq]
  have v :=
    PointedFunctor.rightAdjoint_atEq (X := bindingCorner b) (Y := pageCorner R c t)
      F.rightAdjointData (Cap.printPair_eq_vacuum _)
  erw [← v]
  exact extend x.bindingInclusion (Compression.cornerDiagram c t D).inclusion _ _ _ _ eq
    (Compression.cornerDiagram c t D).fullyFaithful
    (h _ x.cornerDiagram x.pieceLabels_generate)

def standard (x : BindingComparison c (centralSpan t) b e d)
    (u : CompatibleWithTransport R c)
    {m : CompressedVacuum R c t} (h : ExtendsVacuum t D m d) :
    Cap.PageComparison (m.compressionData D) b where
  annulusInclusion := e
  post := (x.exists_corner_map D u).choose
  haul := (x.exists_corner_map D u).choose.rightAdjointData
  balancedEquiv := Classical.choice (x.page_identification D h _ (x.exists_corner_map D u).choose_spec)

end BindingComparison
end Western.PageAction

namespace Western.PageAction
open Compression OAI.CategoryTheory.DG Skein.SeamAction Skein.EnhancedSewing Decomposition
  Skein.Collar Skein.SpatialAlgebra OAI.CategoryTheory.BigradedDG.Morita.Pointed
  Excision.ChamberOverlap OAI.CategoryTheory.DG.SegalKernel Skein.VacuumPlacement Pages
variable {D : PhasePair} {m : D.Reflection}
    {E : SplitDiagram (TermContext (BoundaryColor .lifted)) DGCat}
    (r : SewingAction m E)

include r in
lemma compatibleWithTransport : CompatibleWithTransport m.diskAction gluingSystem := by
  intro Y Y' M h P M' h' P' S T k w x y
  rw [pagePushforward_eq E, pagePushforward_eq E, spanAction_eq E]
  refine ⟨_, _, PointedFunctor.represents_of .., PointedFunctor.represents_of .., ?_⟩
  have e := congrArg MarkedObject.wire (r.joint_mapLabel w (.zero k)
    (.ofWire E _ x) (.ofWire E _ y))
  change (w.route .lifted).unaryExpression.uno.obj (gluingSystem.join S.split 0 x.minus y) =
    gluingSystem.join T.split 0 ((emptyPlacement w.west).obj x).minus ((emptyPlacement w.east).obj y) at e
  rw [← e]
  exact PointedFunctor.represents_of ..

variable (d : CategoryAction m.diskAction .lifted)
    {Y Y' : Manifold.Collars.OrientedManifold 2} {M : Manifold.Collars.OrientedBody
        Y.toOpenManifold} {N : Manifold.Collars.OrientedBody Y'.toOpenManifold}

abbrev capClass {h} (S : Cutting (BoundaryPiece.ofEast M h) (BoundaryPiece.ofEast M h)) :=
  (r.cap S.split).vacuumModule.kernelClass

include d in
lemma iso_on_cap
    {h h'} {k : Manifold.Collars.OrientedEmbedding Y Y'}
    (S : Cutting (BoundaryPiece.ofEast M h) (BoundaryPiece.ofEast M h))
    (T : Cutting (BoundaryPiece.ofEast N h') (BoundaryPiece.ofEast N h'))
    (l : PieceEmbedding k (BoundaryPiece.ofEast M h) (BoundaryPiece.ofEast N h'))
    (hl : Function.Surjective l.place.f) :
    IsoOnRows (pairedRows m.diskAction S) (capClass r S)
      ((spanAction m.diskAction (.glue S T l l)).kernel ≫ᶜ capClass r T) :=
  (RepresentsVacuum.isoOnRows_iff (.glue S T l l) (representsVacuum_cap r S)
      (representsVacuum_cap r T)).mpr
    (PreservesPoint.seed _ _ (dk_reindexedPageMap r l (pushforward_onto d M.toPiece N.toPiece
            hl)).1 (reindexedPageMap_preservesVacuum E l))

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {s : Page H m.diskAction}
  {b : s.CornerData}

def transportComparison
    {h h'} {k : Manifold.Collars.OrientedEmbedding Y Y'}
    {S : Cutting (BoundaryPiece.ofEast M h) (BoundaryPiece.ofEast M h)}
    (T : Cutting (BoundaryPiece.ofEast N h') (BoundaryPiece.ofEast N h'))
    {e}
    (x : BindingComparison gluingSystem S b e (capClass r S))
    (l : PieceEmbedding k (BoundaryPiece.ofEast M h) (BoundaryPiece.ofEast N h'))
    (hk : Function.Surjective k.f) (hl : Function.Surjective l.place.f) :
    BindingComparison gluingSystem T b (e.comp l.place) (capClass r T) :=
  x.slide d (compatibleWithTransport r) l hk hl ((iso_on_cap r d S T l hl).corner x.cornerDiagram)

end Western.PageAction

namespace Western.PageAction
open OAI.CategoryTheory.DG OAI.CategoryTheory.DG.GrassmannH OAI.CategoryTheory.DG.SegalKernel
  Compression OAI.CategoryTheory.BigradedDG.Morita.Pointed
open _root_.CategoryTheory hiding Arrow

variable {I I' V : Type} {D : CategoryTheory.BigradedDG.Morita.IndexedCategory I}
  {D' : CategoryTheory.BigradedDG.Morita.IndexedCategory I'} {e : V → ℤ}
  {A : AlgebraDiagram V DGCat}
  {X Y X' Y' : ModuleDiagram A}

section
variable {a : KernelCorrespondence D e X Y} {a' : KernelCorrespondence D' e X' Y'}
    {f : ModuleDiagram.Hom X X'} {g : ModuleDiagram.Hom Y Y'}
    {k : I → I'} {F : CategoryTheory.BigradedDG.Morita.QuasiFunctor D D' k}

abbrev FiberwiseIso (a : KernelCorrespondence D e X Y) (v : V)
    {M N : CategoryTheory.BigradedDG.Morita.LeftModule D} (d : DerivedHom M N) :=
  IsIso (mapBimodule ((a.kernelIso M).homEquiv (a.kernelIso N) d) (.one v))

structure PreservesLifts (l : a.BaseChange a' F.bimodule f g)
    (r : CategoryTheory.BigradedDG.Morita.RightAdjoint F) :
    Prop where
  lift_corepresentation {M M' P P'}
      (s : a.Corresponds M P) (s' : a'.Corresponds M' P')
      (d : DerivedHom M (F.bimodule ⊚ M')) :
    SegalKernel.Corepresents (l.homEquiv s s' d) →
    ∃ z : Ho.of (r.bimodule ⊚ M) ≅ Ho.of M',
      ∀ (i : I) (x : M.grassmannH i ()) (y : M'.grassmannH (k i) ()),
        DerivedHom.mapGrassmannH d x = F.grassmannMark i ⋈ₕ y →
          DerivedHom.mapGrassmannH z.hom (pure (r.generator i) ⋈ₕ x) = y
  preserves_iso (v : V) {M N : CategoryTheory.BigradedDG.Morita.LeftModule D} (d : DerivedHom M N) :
    FiberwiseIso a v d → FiberwiseIso a' v (DerivedHom.prepend r.bimodule d)

end

def CorepresentationTransport :=
  ∀ {I I' V : Type} {D : CategoryTheory.BigradedDG.Morita.IndexedCategory I}
    {D' : CategoryTheory.BigradedDG.Morita.IndexedCategory I'} {e : V → ℤ}
    {A : AlgebraDiagram V DGCat}
    {X Y X' Y' : ModuleDiagram A}
    {a : KernelCorrespondence D e X Y} {a' : KernelCorrespondence D' e X' Y'}
    {f : ModuleDiagram.Hom X X'} {g : ModuleDiagram.Hom Y Y'}
    {k : I → I'} {F : CategoryTheory.BigradedDG.Morita.QuasiFunctor D D' k},
    X.Segal → Y.Segal → X'.Segal → Y'.Segal →
    ∀ (l : a.BaseChange a' F.bimodule f g) (r : CategoryTheory.BigradedDG.Morita.RightAdjoint F),
      PreservesLifts l r

variable {a : KernelCorrespondence D e X Y} {a' : KernelCorrespondence D' e X' Y'}
    {f : ModuleDiagram.Hom X X'} {g : ModuleDiagram.Hom Y Y'}
    {k : I → I'} {F : CategoryTheory.BigradedDG.Morita.QuasiFunctor D D' k}
    {l : a.BaseChange a' F.bimodule f g} {r : CategoryTheory.BigradedDG.Morita.RightAdjoint F}

lemma PreservesLifts.climb (h : PreservesLifts l r)
    {v : V} {i : I} {i' : I'}
    {x y x' y'}
    {u : a.FiberMark v i (y, x)} {u' : a'.FiberMark v i' (y', x')}
    {ei : k i = i'} (m : CompatibleTests (F := F) l u u' ei)
    {P P'} {p : VertexClass (X := Y) (Y := X) P v y x} {p' : VertexClass (X := Y') (Y := X') P' v y' x'}
    {b b'} (e : RepresentsPoint u p b) (e' : RepresentsPoint u' p' b')
    (t : MapOver g f P P')
    (c : SegalKernel.Corepresents t)
    (w : HEq (MapOver.mapVertexClass t p) p') :
    (PointedFunctor.of (atObject D i) (atObject D' i') F ei).rightAdjoint ≫ᶜ b = b' := by
  subst i'
  obtain ⟨M, s, e⟩ := e
  obtain ⟨M', s', e'⟩ := e'
  obtain ⟨d, rfl⟩ := (l.homEquiv s s').surjective t
  obtain ⟨z, k⟩ := h.lift_corepresentation s s' d c
  exact (RepresentsClass.via ((RepresentsClass.adjoint_graph r i).comp e) z
    (k i _ _ ((test_image m s s' d p p').mpr w))).unique e'

lemma PreservesLifts.iso_on_rows (h : PreservesLifts l r)
    {v : V}
    {U : I → Prop} {U' : I' → Prop}
    {p : GeneratingRows X Y v U} {p' : GeneratingRows X' Y' v U'}
    (s : HasRowTests a p) (s' : HasRowTests a' p')
    {i : I} {i' : I'} (e : k i = i')
    {b c : KernelClass (atObject D i) atObjectUnit} (n : IsoOnRows U b c) :
    IsoOnRows U' ((PointedFunctor.of (atObject D i) (atObject D' i') F e).rightAdjoint ≫ᶜ b)
      ((PointedFunctor.of (atObject D i) (atObject D' i') F e).rightAdjoint ≫ᶜ c) :=
  IsoOnRows.up r e U U' (fun d w =>
    (s'.bijectiveOnRows_iff_isIso (a'.kernelIso _) (a'.kernelIso _) _).mpr
      (h.preserves_iso v d ((s.bijectiveOnRows_iff_isIso _ _ d).mp w))) n

end Western.PageAction

namespace Western.PageAction
open Compression OAI.CategoryTheory.DG Skein.SeamAction Skein.EnhancedSewing Decomposition
  Skein.Collar Skein.SpatialAlgebra OAI.CategoryTheory.BigradedDG.Morita.Pointed
  Excision.ChamberOverlap OAI.CategoryTheory.DG.SegalKernel Skein.VacuumPlacement Pages
variable {D : PhasePair} {m : D.Reflection}
    {E : SplitDiagram (TermContext (BoundaryColor .lifted)) DGCat}
    (r : SewingAction m E)

variable {rt : HeightSplitting} {p : SeamDecomposition rt} {o : WestComplement p} {a : WestPages o}
    (t : CompressedPages a)
    (law : CorepresentationTransport)

include law

lemma extend_cap_eq :
    (spanAction m.diskAction (spanMap t)).rightAdjoint ≫ᶜ capClass r (centralSpan t) =
      (compressedVacuum r t).module.kernelClass := by
  rw [spanAction_eq E]
  obtain ⟨l, h⟩ := horizontal r (spanMap t)
  exact (law (r.segal _) (r.segal _) (r.segal _) (r.segal _) l
    ((spanMap t).inducedGluingMap m.diskAction .lifted).rightAdjointData).climb h
      (representsVacuum_cap r (centralSpan t)) (representsVacuum_compressedPoint r t)
      _ (graphCompositeCell_corepresents _ _ _ _ _)
      (comparison_point ..)

lemma extendsVacuum (d : CategoryAction m.diskAction .lifted) :
    ExtendsVacuum t d (compressedVacuum r t) (capClass r (centralSpan t)) := by
  apply extend_vacuum t (extend_cap_eq r t law)
  intro v n
  rw [spanAction_eq E]
  obtain ⟨l, _⟩ := horizontal r (spanMap t)
  exact (law (r.segal _) (r.segal _) (r.segal _) (r.segal _) l
    ((spanMap t).inducedGluingMap m.diskAction .lifted).rightAdjointData).iso_on_rows
      (hasRowTests r (centralSpan t)) (hasRowTests r (joinedSpan t)) (vacuum_fixed E (spanMap t)) n

variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {s : Page H m.diskAction}
  {b : s.CornerData}

def standardPage (d : CategoryAction m.diskAction .lifted) {e}
    (x : BindingComparison gluingSystem (centralSpan t) b e (capClass r (centralSpan t))) :
    Cap.PageComparison ((compressedVacuum r t).compressionData d) b :=
  x.standard d (compatibleWithTransport r) (extendsVacuum r t law d)

end Western.PageAction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Western.PageAction
open Decomposition.Compression
open Decomposition Manifold.Collars.InteriorCuts Skein.SeamAction
open Manifold.Gluing Manifold.Surface Manifold.Cutting
open Decomposition.Western

variable (r : CorridorWidth)

def band (z : threeAnnuli.X) : (trimmedSeam r).cell.frame.X :=
  (scaleAngle r z.2.2, z.1, (z.2.1 : Circle)⁻¹)

lemma band_positive :
    Manifold.Orientation.PreservesOrientation threeAnnuli.orientation
      (trimmedSeam r).orientedBoundary.orientation.neg (band r) := by
  have h := (scaleAngle_pos r).leftProd Manifold.Orientation.negative_reflect_circ
  rw [Manifold.Orientation.leftFirst_neg_right] at h
  apply Manifold.Orientation.positive_of
  rintro ⟨i, x⟩
  exact ((annulusInclusion i).preservesOrientation.pointwise x).of_comp_right
    (((Manifold.Orientation.positive_swap_tail_head Manifold.Orientation.circleOrientation Manifold.Orientation.bandOrientation).comp
      (h.comp (positive_arm r i).neg)).pointwise _)

def panelInclusion : Manifold.Collars.OrientedEmbedding threeAnnuli (trimmedSeam r).cell.frame where
  f := band r
  preservesOrientation := band_positive r
  inj := by
    rintro ⟨i, x, y⟩ ⟨j, x', y'⟩ e
    obtain ⟨t, a⟩ := Prod.mk.inj e
    exact Prod.ext (Prod.mk.inj a).1 (Prod.ext (inv_injective (Prod.mk.inj a).2)
      ((scaleAngle_bij r).1 t))

lemma surjective_panel : Function.Surjective (panelInclusion r).f := by
  rintro ⟨v, i, x⟩
  obtain ⟨y, rfl⟩ := (scaleAngle_bij r).2 v
  exact ⟨(i, (x : Circle)⁻¹, y), Prod.ext rfl (Prod.ext rfl (inv_inv x))⟩

lemma legs (i : Fin 3) : fourHoledEnds.endIndex i = markings i.succ := by
  fin_cases i <;> rfl

lemma hem_cuff (z : threeAnnuli.X) (t : OpenUnit) :
    (spanTrimmedSurface r).f (fourHoledEnds.eastPage.collarMap (z, t)) =
      (trimmedSeam r).cell.side.collarMap ((panelInclusion r).f z, t) := by
  rcases z with ⟨i, x, y⟩
  change (spanTrimmedSurface r).f (fourHoledEnds.endCollar.cell.manifold.innerCollar _) = _
  erw [OpenCollar.innerCollar_cell fourHoledEnds.endCollar, ThreeEnds.endCollar_apply, legs]
  exact spanTrimmedSurface_cuff ..

def cuffPageEmbedding :
    PieceEmbedding (panelInclusion r) fourHoledEnds.eastPage (trimmedSeam r).cell.side where
  place := spanTrimmedSurface r
  meets x y t _ := by
    constructor
    · intro e
      obtain ⟨z, rfl⟩ := surjective_panel r y
      exact ⟨z, (spanTrimmedSurface r).inj (e.trans (hem_cuff r z t).symm), rfl⟩
    · rintro ⟨z, rfl, rfl⟩
      exact hem_cuff ..

end Western.PageAction

namespace Western.PageAction
open Decomposition Skein.EnhancedSewing Manifold.Collars.InteriorCuts Skein.SeamAction
  PageResolution PageEstimates Pages
variable {H : CategoryTheory.BigradedDG.Morita.PerfectHulls} {R : PhasedCategories} {s : Page H R}

def transferBinding (b : s.CornerData) (y : DiagonalSplitting s) : s.CornerData := { b with
  corner := y.B
  pair := y.pair
  diagonal := y.diag
  restrictDiagonal_equiv := y.split }

def ofCornerDiagram {n : ℕ} {c : Gluing} (T : ThreeEnds n)
    (L : PageSummands H R n) (b : L.page.CornerData) (r : CompressionFullyFaithful R)
    (S : Cutting T.eastPage T.eastPage) (q : Cuffs.diagonalSewing (L := L) c S)
    (D : DoubleModule R c S.split .lifted)
    (h : diagonalSplitting b = Cuffs.pairingOfSewing r S q D) :
    BindingComparison c S b (.refl _) D.vacuumModule.kernelClass := by
  change BindingComparison c S (transferBinding b (diagonalSplitting b)) _ _
  rw [h]
  exact
    { pageInclusion := (Cuffs.entrance T L).inclusion
      generates := (Cuffs.entrance_morita T L r).generates
      marks := (Cuffs.entrance T L).inclusion_obj
      bindingInclusion := q.inclusion
      fullyFaithful := q.fullyFaithful
      sends := q.inclusion_obj
      diagonal_eq := q.restrict_class _ }

open OAI.CategoryTheory.DG Skein.Collar Skein.SpatialAlgebra
  OAI.CategoryTheory.BigradedDG.Morita.Pointed Excision.ChamberOverlap Skein.VacuumPlacement
variable {D : PhasePair} {m : D.Reflection}
    {E : SplitDiagram (TermContext (BoundaryColor .lifted)) DGCat}
    (r : SewingAction m E)

open Decomposition.Western

def pageComparison (d : CategoryAction m.diskAction .lifted)
    (L : PageSummands H m.diskAction 3) (b : L.page.CornerData)
    (v : CorridorWidth) (rides : CompressionFullyFaithful m.diskAction)
    (S : Cutting fourHoledEnds.eastPage fourHoledEnds.eastPage) (q : Cuffs.diagonalSewing
        (L := L) gluingSystem S)
    (h : diagonalSplitting b = Cuffs.pairingOfSewing rides S q (r.cap S.split))
    (T : Cutting (Compression.trimmedSeam v).cell.side (Compression.trimmedSeam v).cell.side) :
    BindingComparison gluingSystem T b (Compression.spanTrimmedSurface v) (capClass r T) :=
  transportComparison r d T (ofCornerDiagram fourHoledEnds L b rides S q _ h)
    (cuffPageEmbedding v) (surjective_panel v) (Compression.spanTrimmedSurface_surj v)

end Western.PageAction

namespace Western.PageAction

open _root_.CategoryTheory hiding Arrow

lemma preserves_corepresentation : CorepresentationTransport := by
  intro I I' V D D' e A X Y X' Y' a a' f g k F hx hy hx' hy' l r
  constructor
  · intro M M' P P' s s' d corep
    have := l.isIso_mateLeft r s s' d corep
    exact ⟨asIso (r.mateLeft.symm d), fun _ x y => (r.sp_mateLeft_iff d x y).mpr⟩
  · intro v M N d
    exact l.isIso_eval_prepend r hx hy hx' hy'
      (a.kernelIso _) (a.kernelIso _) (a'.kernelIso _) (a'.kernelIso _) d (.one v)

end Western.PageAction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Western

def fourCuffAction : Cap.PageComparison compressedPage (Pages.cuffBinding .four) :=
  PageAction.standardPage (Excision.Pasting.sewingModel.sewingAction .lifted)
    Decomposition.compressedPages PageAction.preserves_corepresentation
    (Excision.Phase.placementAction .lifted)
    (PageAction.pageComparison (Excision.Pasting.sewingModel.sewingAction .lifted)
        (Excision.Phase.placementAction .lifted) Pages.Checkerboard.fourCuffPage
        (Pages.cuffBinding .four)
      Decomposition.Western.presentation.width Pages.Cuffs.collar_actions Pages.Cuffs.fourCuffSpan Pages.Cuffs.fourCuffSewing rfl (PageAction.centralSpan Decomposition.compressedPages))

end Western

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

namespace Western

def linkComparison : Cap.IdentifiedPair (pageCharts .B) (pageCharts .C) fourCuffAction :=
  Links.pageComparison (F := Annulus.MixedDiagrams.diagramActions)
    (u := Pages.Checkerboard.fourCuffPage.top) Decomposition.Compression.diagram
    Annulus.ParallelCores.diagrams.operations
    (Pages.Checkerboard.slab_duality Manifold.PlanarMulticurve.oneToThree_three)
    fourCuffAction (pageCharts .B) (pageCharts .C)
    rfl rfl rfl

end Western

end

end OAI.Geometry.ExoticSphere
