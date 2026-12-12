import OAI.CategoryTheory.BigradedDG.Morita.MultimapsOnEndomorphisms
import OAI.Geometry.Skein.TangleOperad.Laws

/-!
The action of a tangle insertion on endomorphism classes respects isotopy, units and substitution.
-/

open scoped OAI.CategoryTheory.BigradedDG.Morita

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp

open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory
  OAI.CategoryTheory.BigradedDG.Morita.BundledCategory.Multimap OAI.Geometry.Skein.EnhancedSewing
  OAI.Geometry.Skein.PhasedTangle
open Function

namespace Geometry.Skein.TangleOperad.OperadLaws

variable {F : TangleOperad} (P : F.OperadLaws) {h : PhaseMode}
variable {I J : Type} [Finite I] {M : I → Manifold.Collars.CollaredPiece 2}
  {N : Manifold.Collars.CollaredPiece 2}
variable (s : ∀ i, Color h (M i)) (k : Color h N)
  (p : Insertion (fun i => (s i).background) k.background)

lemma insertEndomorphismClass_unit [Subsingleton I] (i : I) (t) :
    (P.onMorphisms s (s i) (.unit _ i)).mapEndClass t = t i := by
  refine Eq.trans ?_ (EndClass.representative_classOf _)
  exact classOf_eq_iff.mpr ⟨_, (P.unit s i).square _
    (singleActive_zero (fun _ => Morita.DegreeZeroEnd.gr _))⟩

lemma insertEndomorphismClass_path (q : unitInterval → Insertion (fun i => (s i).background)
      k.background)
    (hq : InsertionFamily FramedFamily.R (s := unitInterval) q) (t) :
    (P.onMorphisms s k (q 0)).mapEndClass t = (P.onMorphisms s k (q 1)).mapEndClass t :=
  classOf_eq_iff.mpr ⟨_, (P.path s k q hq).square _ (singleActive_zero
        (fun _ => Morita.DegreeZeroEnd.gr _))⟩

lemma insertEndomorphismClass_subst [Finite J] {L : J → Manifold.Collars.CollaredPiece 2}
    (a : ∀ j, Color h (L j))
    {K : I → Type} [∀ i, Finite (K i)] {r : ∀ i, K i → J} (hr : InputPartition r)
    (q : ∀ i, Insertion (fun u => (a (r i u)).background) (s i).background) (t) :
    (P.onMorphisms a k (p.subst _ hr q)).mapEndClass t =
      (P.onMorphisms s k p).mapEndClass (fun i =>
        (P.onMorphisms (fun u => a (r i u)) (s i) (q i)).mapEndClass (fun u => t (r i u))) := by
  let b i := (P.onMorphisms (fun u => a (r i u)) (s i) (q i)).mapEnds
    (fun u => (t (r i u)).representative)
  change _ = (P.onMorphisms s k p).mapEndClass (fun i => (F.category (s i)).classOf (b i))
  rw [GradedMultimap.mapEndClass_classOf]
  exact classOf_eq_iff.mpr ⟨_, (P.subst s k p a hr q).square _
    (singleActive_zero (fun _ => Morita.DegreeZeroEnd.gr _))⟩

lemma insertEndomorphismClass_two {B : Bool → Manifold.Collars.CollaredPiece 2}
    (s : ∀ i, Color h (B i)) (p) (t u) :
    (P.onMorphisms s k p).mapEndClass (both t u) = (P.two s k p).mapEndClass₂ t u := by
  let a := both (X := fun i => (F.category (s i)).EndClass) t u
  let g i := (a i).representative
  refine Eq.trans ?_ (congrArg₂ (P.two s k p).mapEndClass₂ (EndClass.representative_classOf t)
      (EndClass.representative_classOf u))
  rw [QuasiFunctor.mapEndClass₂_classOf]
  change (F.category k).classOf
      ((P.onMorphisms s k p).mapEnds (x := fun i => (a i).base) g) = _
  let S i := F.category (s i)
  let w (x : ∀ i, S i) (g : ∀ i, Morita.DegreeZeroEnd (S i).underlying (x i)) :=
    (F.category k).classOf ((P.onMorphisms s k p).mapEnds (x := x) g)
  suffices hh : ∀ x g, w x g =
      (F.category k).classOf ((P.two s k p).pairEnd (g false) (g true)) from hh _ _
  intro x
  rw [← both_eta x]
  generalize x false = y
  generalize x true = z
  intro h
  unfold w
  apply classOf_congr
  rw [QuasiFunctor.pairEnd_cls, P.two_h _ _ _ _ _ (Or.inl ⟨0, Morita.DegreeZeroEnd.gr _⟩)]
  exact congrArg (fun h => (P.onMorphisms s k p).map (x := both y z) (y := both y z) h)
    (funext (by intro i; cases i <;> rfl))

end Geometry.Skein.TangleOperad.OperadLaws

namespace Geometry.Skein.TangleOperad.OperadLaws

variable {F : TangleOperad} (P : F.OperadLaws) (B : EmptyBoundaryOps) (h : PhaseMode)

abbrev unaryClass (M N : Manifold.Collars.CollaredPiece 2)
    (e : Manifold.Collars.OrientedEmbedding M.inside N.inside) :
    F.nil h M ⥤ₕ F.nil h N :=
  P.one (Color.empty h M) (Color.empty h N) (phasedUnary (B.one _ _ _ e))

abbrev binaryClass (M L N : Manifold.Collars.CollaredPiece 2)
    (e : TangleCategory.SplitPlace M.inside L.inside N.inside) :
    Bifunctor (F.nil h M) (F.nil h L) (F.nil h N) :=
  P.two (fun i => Color.ofBoundary (pairAt (EnhancedSewing.nil h M) (EnhancedSewing.nil h L) i))
    (Color.empty h N)
    (phasedBinary (B.binaryOp _ _ _ _ e))

end Geometry.Skein.TangleOperad.OperadLaws

end

end OAI
