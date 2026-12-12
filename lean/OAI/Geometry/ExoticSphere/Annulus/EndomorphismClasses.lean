import OAI.Geometry.ExoticSphere.Annulus.DisjointPlacements
import OAI.Geometry.Skein.TangleOperad.EndomorphismClasses

/-!
Disjoint placements act on conjugacy classes of degree-zero endomorphisms compatibly with
substitution.
-/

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

namespace Geometry.ExoticSphere.Annulus.BandDuality.DisjointPlacements

variable {I J : Type} [Finite I] {M : I → Manifold.Collars.CollaredPiece 2}
  {N : Manifold.Collars.CollaredPiece 2}
variable (v : DisjointPlacements M N) {F : Skein.TangleOperad} (P : F.OperadLaws) (h : PhaseMode)

def actOnClasses : (∀ i, (F.nil h (M i)).EndClass) → (F.nil h N).EndClass :=
  (v.perfectMap P h).mapEndClass

variable {h}

lemma actOnClasses_pulse (x : ∀ i, F.nil h (M i)) :
    v.actOnClasses P h (fun i => (F.nil h (M i)).idClass (x i)) =
      (F.nil h N).idClass (v.on F h x) :=
  (v.perfectMap P h).mapEndClass_idClass _

lemma actOnClasses_vacuum :
    v.actOnClasses P h (fun i => (F.nil h (M i)).idClass (F.objectOfBasedTangle emptyTangle)) =
      (F.nil h N).idClass (F.objectOfBasedTangle emptyTangle) :=
  (v.actOnClasses_pulse P _).trans (idClass_eq_iff.mpr (v.on_vacuum P))

lemma actOnClasses_unit [Subsingleton I] (i : I) (v : DisjointPlacements M (M i))
    (hi : (v.e i).f = id) (t) :
    v.actOnClasses P h t = t i := by
  unfold actOnClasses perfectMap
  rw [op_unit i v hi]
  exact P.insertEndomorphismClass_unit ..

lemma actOnClasses_subst [Finite J] {L : J → Manifold.Collars.CollaredPiece 2}
    {K : I → Type} [∀ i, Finite (K i)] {r : ∀ i, K i → J} (hr : InputPartition r)
    (w : ∀ i, DisjointPlacements (fun u => L (r i u)) (M i)) (t) :
    (v.subst hr w).actOnClasses P h t =
      v.actOnClasses P h (fun i => (w i).actOnClasses P h (fun u => t (r i u))) := by
  unfold actOnClasses perfectMap
  rw [op_subst]
  exact P.insertEndomorphismClass_subst (fun i => Skein.TangleOperad.Color.empty h (M i))
    (Skein.TangleOperad.Color.empty h N) (v.op h) (fun j => Skein.TangleOperad.Color.empty h (L j))
    hr (fun i => (w i).op h) t

lemma actOnClasses_equiv [Finite J] (f : I ≃ J) {L : J → Manifold.Collars.CollaredPiece 2}
    (w : DisjointPlacements L N)
    (t) :
    w.actOnClasses P h t =
      (w.reindex f f.injective).actOnClasses P h (fun i => t (f i)) := by
  have hv : InputPartition (fun i (_ : Unit) => f i) := by
    constructor
    · rintro ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩ e
      cases f.injective e; rfl
    · intro j
      exact ⟨⟨_, ()⟩, f.apply_symm_apply j⟩
  let v (i) : DisjointPlacements (fun _ : Unit => L (f i)) (L (f i)) :=
    single (.refl _)
  refine (congrArg (fun w : DisjointPlacements L N => w.actOnClasses P h t)
    ((w.reindex f f.injective).subst_eq hv v w (fun _ _ => rfl)).symm).trans ?_
  rw [actOnClasses_subst]
  exact congrArg _ (funext fun i => actOnClasses_unit P () (v i) rfl _)

end Geometry.ExoticSphere.Annulus.BandDuality.DisjointPlacements

namespace Geometry.ExoticSphere.Annulus.BandDuality.DisjointPlacements
variable {N A : Manifold.Collars.CollaredPiece 2} {F : Skein.TangleOperad} (P : F.OperadLaws)
  {h : PhaseMode}

lemma actOnClasses_single (B : EmptyBoundaryOps) (e : Manifold.Collars.OrientedEmbedding A.inside
      N.inside) (t) :
    (single e).actOnClasses P h (fun _ => t) = (P.unaryClass B h A N e).mapEndClass t := by
  unfold actOnClasses perfectMap
  rw [single_op B]
  obtain ⟨_, a, rfl⟩ := t.exists_classOf
  rw [QuasiFunctor.mapEndClass_classOf, GradedMultimap.mapEndClass_classOf]
  exact classOf_congr (P.one_h _ _ _ a.cls).symm

private abbrev Mark (F : Skein.TangleOperad) (h : PhaseMode)
    (N : Manifold.Collars.CollaredPiece 2) :=
  Σ (M : Manifold.Collars.CollaredPiece 2) (s : Skein.TangleOperad.Color h M),
    Manifold.Collars.OrientedEmbedding M.inside N.inside × DecoratedTangle s.background ×
      (F.category s).EndClass

private lemma compare
    {M M' : Bool → Manifold.Collars.CollaredPiece 2} {s : ∀ i, Skein.TangleOperad.Color h (M i)}
      {s' : ∀ i, Skein.TangleOperad.Color h (M' i)}
    {k : Skein.TangleOperad.Color h N}
    {p : Insertion (fun i => (s i).background) k.background}
    {q : Insertion (fun i => (s' i).background) k.background}
    {t : ∀ i, (F.category (s i)).EndClass} {t' : ∀ i, (F.category (s' i)).EndClass}
    (a : ∀ i, DecoratedTangle (s i).background) (a' : ∀ i, DecoratedTangle (s' i).background)
    (e : ∀ i, (⟨_, _, p.placements i, a i, t i⟩ : Mark F h N) = ⟨_, _, q.placements i, a' i, t' i⟩)
    (hit : p.insert a = q.insert a') :
    (P.onMorphisms s k p).mapEndClass t = (P.onMorphisms s' k q).mapEndClass t' := by
  cases show M = M' from funext (fun i => congrArg Sigma.fst (e i))
  replace e := fun i => sigma_mk_injective (e i)
  cases show s = s' from funext (fun i => congrArg Sigma.fst (e i))
  replace e := fun i => sigma_mk_injective (e i)
  cases show a = a' from funext (fun i => congrArg (fun t => t.2.1) (e i))
  cases show t = t' from funext (fun i => congrArg (fun t => t.2.2) (e i))
  cases Insertion.insertionSample_ext (funext (fun i => congrArg Prod.fst (e i))) a hit
  rfl

lemma actOnClasses_binary (B : EmptyBoundaryOps) (D : Bool → Manifold.Collars.CollaredPiece 2)
    (e : Skein.TangleCategory.SplitPlace (D false).inside (D true).inside N.inside) (t) :
    (binary D e).actOnClasses P h t =
      (P.binaryClass B h (D false) (D true) N e).mapEndClass₂ (t false) (t true) := by
  unfold Skein.TangleOperad.OperadLaws.binaryClass
  rw [← P.insertEndomorphismClass_two]
  refine compare P (fun _ => decoratedTangle emptyTangle) (both (decoratedTangle emptyTangle)
      (decoratedTangle emptyTangle)) ?_ ?_
  · rintro (_|_)
    · rw [show (phasedBinary _).placements false = _ from (B.binary_supported ..).1]; rfl
    · rw [show (phasedBinary _).placements true = _ from (B.binary_supported ..).2.1]; rfl
  · rw [action_vacuum]; exact (congrArg decoratedTangle (B.binary_empty ..)).symm

end Geometry.ExoticSphere.Annulus.BandDuality.DisjointPlacements

end

end OAI
