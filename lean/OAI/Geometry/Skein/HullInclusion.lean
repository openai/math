import OAI.Geometry.ExoticSphere.Annulus.EndomorphismClasses
import OAI.Geometry.Skein.PerfectActionComparison

/-!
Fully faithful inclusions into the perfect hull preserve tangle operations on isomorphism classes,
including specialization in either input.
-/

namespace OAI.Geometry.Skein.TangleOperad.HullComparison

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing PhasedTangle
open OAI.CategoryTheory.BigradedDG.Morita.BundledCategory hiding QuasiFunctor
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp

variable {H : Morita.PerfectHulls} {R : PhasedCategories} {F : PerfectAction H R}
  {P : F.action.OperadLaws} (c : F.Comparison P)
  {h : PhaseMode} {r s t z : PhasedSite h}

lemma injective_of_fullyFaithful {A B : Morita.BundledCategory} {G : A ⥤ₕ B}
    (ff : G.underlying.FullyFaithful) :
    Function.Injective G.mapEndClass := by
  intro t u e
  obtain ⟨x, a, rfl⟩ := t.exists_classOf
  obtain ⟨y, b, rfl⟩ := u.exists_classOf
  rw [QuasiFunctor.mapEndClass_classOf, QuasiFunctor.mapEndClass_classOf, classOf_eq_iff] at e
  obtain ⟨p, hp⟩ := e
  refine classOf_eq_iff.mpr ⟨p.lift ff, (ff x y).1 ?_⟩
  rw [G.underlying.mapCohomology_mul, G.underlying.mapCohomology_mul,
      show G.underlying.mapCohomology (p.lift ff).val = _ from Morita.CohomologyMap.apply_inv ..]
  exact hp

abbrev unaryFunctor (R : PhasedCategories) (u : UnaryOp r z) : (R.C r).bundled ⥤ₕ (R.C z).bundled :=
  ⟨_, R.one u⟩

abbrev binaryFunctor (R : PhasedCategories) (d : BinaryOp s t z) :
    Bifunctor (R.C s).bundled (R.C t).bundled (R.C z).bundled :=
  ⟨_, R.binaryOp d⟩

abbrev includeClass (H : Morita.PerfectHulls) (R : PhasedCategories) (r : PhasedSite h) :=
  (H.hull (R.C r)).inclusionFunctor.mapEndClass

lemma includeClass_injective (H : Morita.PerfectHulls) (R : PhasedCategories) (r : PhasedSite h) :
    Function.Injective (includeClass H R r) :=
  injective_of_fullyFaithful (H.hull (R.C r)).fullyFaithful

include c

lemma includeClass_unary (u : UnaryOp r z) (t) :
    includeClass H R z ((unaryFunctor R u).mapEndClass t) =
      (P.onMorphisms (fun _ => Color.ofBoundary r) (Color.ofBoundary z) (phasedUnary u)).mapEndClass
        (fun _ => includeClass H R r t) := by
  have e := (c.compareUnary u).mapEndClass t
  rw [QuasiFunctor.mapEndClass_after, QuasiFunctor.mapEndClass_after] at e
  apply e.symm.trans
  obtain ⟨_, a, eq⟩ := (includeClass H R r t).exists_classOf
  unfold includeClass at *
  rw [← eq, QuasiFunctor.mapEndClass_classOf]
  refine Eq.trans ?_ ((P.onMorphisms (fun _ => Color.ofBoundary r) (Color.ofBoundary z)
        (phasedUnary u)).mapEndClass_classOf
    (fun _ => a)).symm
  exact classOf_congr (P.one_h (Color.ofBoundary r) (Color.ofBoundary z) (phasedUnary u) a.cls)

lemma includeClass_binary (d : BinaryOp s t z) (a b) :
    includeClass H R z ((binaryFunctor R d).mapEndClass₂ a b) =
      (P.onMorphisms (fun i => Color.ofBoundary (pairAt s t i)) (Color.ofBoundary z)
          (phasedBinary d)).mapEndClass
        (both (includeClass H R s a) (includeClass H R t b)) := by
  have e := (c.compareBinary d).mapEndClass₂ a b
  rw [QuasiFunctor.mapEndClass₂_plug, QuasiFunctor.mapEndClass₂_after] at e
  rw [P.insertEndomorphismClass_two]
  exact e.symm

omit c in
lemma includeClass_nullary (P : F.action.OperadLaws) (r : PhasedSite h)
    (y : EnhancedSewing.PhasedTangle s) (a) :
    includeClass H R s ((R.C s).bundled.idClass y) =
      (P.onMorphisms (fun _ : Empty => Color.ofBoundary r) (Color.ofBoundary s)
          (.null _ (decoratedTangle y))).mapEndClass
        (fun _ => includeClass H R r a) := by
  unfold includeClass
  rw [QuasiFunctor.mapEndClass_idClass]
  let v : Empty → DecoratedTangle (Color.ofBoundary r).background := Empty.elim
  apply Eq.symm
  refine Eq.trans ?_ (idClass_eq_iff.mpr (P.compatible_objects (fun _ => Color.ofBoundary r)
        (Color.ofBoundary s)
    (.null _ (decoratedTangle y)) v))
  refine Eq.trans ?_ ((P.onMorphisms (fun _ => Color.ofBoundary r) (Color.ofBoundary s)
        (.null _ (decoratedTangle y))).mapEndClass_idClass _)
  exact congrArg _ (funext (fun i => i.elim))

lemma unary_isotopy (u : unitInterval → UnaryOp r z)
    (w : InsertionFamily FramedFamily.R (s := unitInterval) (fun i => phasedUnary (u i))) (a) :
    (unaryFunctor R (u 0)).mapEndClass a = (unaryFunctor R (u 1)).mapEndClass a := by
  apply includeClass_injective H R
  rw [includeClass_unary c, includeClass_unary c]
  exact P.insertEndomorphismClass_path (fun _ => Color.ofBoundary r) (Color.ofBoundary z) _ w _

private lemma exists_composite (d : BinaryOp s t z)
    {J : Bool → Type} [∀ i, Finite (J i)]
    (sp : InputPartition (fun i (_ : J i) => ()))
    (q : ∀ i, Insertion (fun _ : J i => site r) (paired s t i))
    (i : Bool) (j : J i) (g : (q i).gauges j = 1) :
    ∃ v : UnaryOp r z, v.embedding.f = ((phasedBinary d).placements i).f ∘ ((q i).placements j).f ∧
      ∀ a x y,
        includeClass H R s x = (P.onMorphisms (fun _ => Color.ofBoundary r) (Color.ofBoundary s)
            (q false)).mapEndClass (fun _ => includeClass H R r a) →
        includeClass H R t y = (P.onMorphisms (fun _ => Color.ofBoundary r) (Color.ofBoundary t)
            (q true)).mapEndClass (fun _ => includeClass H R r a) →
        (binaryFunctor R d).mapEndClass₂ x y = (unaryFunctor R v).mapEndClass a := by
  have hg : ((phasedBinary d).subst (fun _ => site r) sp q).gauges = 1 := by
    funext u
    exact ((phasedBinary d).gauges_subst (fun _ => site r) sp q i j).trans ((one_mul _).trans g)
  refine ⟨asPhasedUnary r z _ hg, congrArg Manifold.Collars.OrientedEmbedding.f
      ((phasedBinary d).placements_subst (fun _ => site r) sp q i j), ?_⟩
  intro a x y sx sy
  apply includeClass_injective H R
  rw [includeClass_binary c, includeClass_unary c, phasedUnary_asPhasedUnary]
  apply Eq.trans _ (P.insertEndomorphismClass_subst (fun i => Color.ofBoundary (pairAt s t i))
      (Color.ofBoundary z)
    (phasedBinary d) (fun _ => Color.ofBoundary r) sp q _).symm
  exact congrArg _ (funext (both sx sy))

lemma specialize_left (u : UnaryOp r s) (d : BinaryOp s t z) (y : EnhancedSewing.PhasedTangle t) :
    ∃ v : UnaryOp r z, v.embedding.f = d.leftEmbedding.f ∘ u.embedding.f ∧
      ∀ a, (binaryFunctor R d).mapEndClass₂ ((unaryFunctor R u).mapEndClass a)
        ((R.C t).bundled.idClass y) =
        (unaryFunctor R v).mapEndClass a := by
  let J : Bool → Type := both (X := fun _ => Type) Unit Empty
  have : ∀ i, Finite (J i) := both (inferInstanceAs (Finite Unit)) (inferInstanceAs (Finite Empty))
  have sp : InputPartition (fun i (_ : J i) => ()) :=
    ⟨by rintro ⟨(_|_),⟨⟩⟩ ⟨(_|_),⟨⟩⟩; exact fun _ => rfl,fun _ => ⟨⟨false,()⟩,rfl⟩⟩
  obtain ⟨v, e, f⟩ :=
    exists_composite (r := r) (J := J) c d sp (both (phasedUnary u) (.null _ (decoratedTangle y)))
      false () rfl
  exact ⟨v, e, fun a => f a _ _ (includeClass_unary c u a) (includeClass_nullary P r y a)⟩

lemma specialize_right (u : UnaryOp r t) (d : BinaryOp s t z) (y : EnhancedSewing.PhasedTangle s) :
    ∃ v : UnaryOp r z, v.embedding.f = d.rightEmbedding.f ∘ u.embedding.f ∧
      ∀ a, (binaryFunctor R d).mapEndClass₂ ((R.C s).bundled.idClass y)
        ((unaryFunctor R u).mapEndClass a) =
        (unaryFunctor R v).mapEndClass a := by
  let J : Bool → Type := both (X := fun _ => Type) Empty Unit
  have : ∀ i, Finite (J i) := both (inferInstanceAs (Finite Empty)) (inferInstanceAs (Finite Unit))
  have sp : InputPartition (fun i (_ : J i) => ()) :=
    ⟨by rintro ⟨(_|_),⟨⟩⟩ ⟨(_|_),⟨⟩⟩; exact fun _ => rfl,fun _ => ⟨⟨true,()⟩,rfl⟩⟩
  obtain ⟨v, e, f⟩ :=
    exists_composite (r := r) (J := J) c d sp (both (.null _ (decoratedTangle y)) (phasedUnary u))
      true () rfl
  exact ⟨v, e, fun a => f a _ _ (includeClass_nullary P r y a) (includeClass_unary c u a)⟩

end

end OAI.Geometry.Skein.TangleOperad.HullComparison
