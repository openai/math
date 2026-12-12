import OAI.CategoryTheory.GradedTensor.UnitAndAssociator

/-!
Transport of based endomorphisms up to isomorphism through graded functors of one and two variables.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open OAI.Algebra.BigradedComplex BigradedDG
attribute [local irreducible] QuasiFunctor.mapCohomology QuasiFunctor.compose QuasiFunctor.tensor
  Bimodule.comp

namespace BundledCategory

private abbrev BasedEnd (S : BundledCategory) :=
  Σ x : S, DegreeZeroEnd S.underlying x

private def classOfSetoid (S : BundledCategory) : Setoid (BasedEnd S) where
  r x y := IsConjugate x.2.cls y.2.cls
  iseqv := ⟨fun _ => .refl _, .symm, .trans⟩

def EndClass (S : BundledCategory) := Quotient (classOfSetoid S)

def classOf (S : BundledCategory) {x : S} (a : DegreeZeroEnd S.underlying x) : S.EndClass :=
  Quotient.mk _ ⟨x, a⟩

abbrev idClass (S : BundledCategory) (x : S) : S.EndClass := S.classOf (x := x) 1

variable {S T U : BundledCategory} {x x' : S}

lemma classOf_eq_iff {a : DegreeZeroEnd S.underlying x} {b : DegreeZeroEnd S.underlying x'} :
    S.classOf a = S.classOf b ↔ IsConjugate a.cls b.cls :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

lemma classOf_congr {a b : DegreeZeroEnd S.underlying x} (e : a.cls = b.cls) :
    S.classOf a = S.classOf b :=
  congrArg _ (DegreeZeroEnd.unique e)

lemma classOf_isomorphic {a : DegreeZeroEnd S.underlying x} {b : DegreeZeroEnd S.underlying x'}
    (h : S.classOf a = S.classOf b) : S.Isomorphic x x' :=
  let ⟨i, _⟩ := classOf_eq_iff.mp h
  ⟨i⟩

lemma idClass_eq_iff : S.idClass x = S.idClass x' ↔ S.Isomorphic x x' :=
  ⟨classOf_isomorphic, fun h => classOf_eq_iff.mpr ⟨h.some, by
    unfold CohomologyIso.Square
    rw [DegreeZeroEnd.one_cls, DegreeZeroEnd.one_cls, cohomComp_id, id_cohomComp]⟩⟩

lemma classOf_central {z : S.Center} {a : DegreeZeroEnd S.underlying x}
    (h : S.classOf a = S.classOf (z.at x')) : a = z.at x :=
  DegreeZeroEnd.unique (classOf_eq_iff.mp h).eq

lemma classOf_circuit (i : S.Iso x x') (a) : S.classOf a = S.classOf (i.conjugateEnd a) :=
  classOf_eq_iff.mpr ⟨i, i.conjugateEnd_square a⟩

lemma EndClass.exists_classOf (t : S.EndClass) :
    ∃ (x : S) (a : DegreeZeroEnd S.underlying x), S.classOf a = t :=
  Quotient.inductionOn t (fun ⟨_, _⟩ => ⟨_, _, rfl⟩)

def QuasiFunctor.mapEndClass (F : S ⥤ₕ T) : S.EndClass → T.EndClass :=
  Quotient.lift (fun ⟨x, a⟩ => T.classOf (F.mapEnd x a)) fun _ _ h => classOf_eq_iff.mpr
    (IsConjugate.map h F)

lemma QuasiFunctor.mapEndClass_classOf (F : S ⥤ₕ T) (a : DegreeZeroEnd S.underlying x) :
    F.mapEndClass (S.classOf a) = T.classOf (F.mapEnd x a) := rfl

lemma QuasiFunctor.mapEndClass_idClass (F : S ⥤ₕ T) (x) :
    F.mapEndClass (S.idClass x) = T.idClass (F.obj x) := congrArg T.classOf (map_one (F.mapEnd x))

lemma QuasiFunctor.mapEndClass_after (G : T ⥤ₕ U) (F : S ⥤ₕ T) (t) :
    (G.after F).mapEndClass t = G.mapEndClass (F.mapEndClass t) := by
  obtain ⟨_, _, rfl⟩ := t.exists_classOf
  exact classOf_congr (G.after_h F _)

lemma CohomologyNatIso.mapEndClass {F G : S ⥤ₕ T} (a : CohomologyNatIso F G) (t) :
    F.mapEndClass t = G.mapEndClass t := by
  obtain ⟨_, _, rfl⟩ := t.exists_classOf
  exact classOf_eq_iff.mpr (a.conjugateMaps _)

variable {y y' : T}

abbrev QuasiFunctor.pairEnd (F : Bifunctor S T U) (a : DegreeZeroEnd S.underlying x)
    (b : DegreeZeroEnd T.underlying y) :
    DegreeZeroEnd U.underlying (F.obj₂ x y) :=
  (F.left y).mapEnd x a * (F.right x).mapEnd y b

lemma QuasiFunctor.pairEnd_cls (F : Bifunctor S T U) (a : DegreeZeroEnd S.underlying x)
    (b : DegreeZeroEnd T.underlying y) :
    (F.pairEnd a b).cls = F.mapCohomology₂ a.cls b.cls := F.pair _ _

def QuasiFunctor.mapEndClass₂ (F : Bifunctor S T U) : S.EndClass → T.EndClass → U.EndClass :=
  Quotient.lift₂ (fun a b => U.classOf (F.pairEnd a.2 b.2)) (by
    intro a b c d ac bd
    obtain ⟨i, h⟩ := ac
    obtain ⟨j, k⟩ := bd
    refine classOf_eq_iff.mpr ⟨F.pairIso i j, ?_⟩

    unfold CohomologyIso.Square at *
    rw [QuasiFunctor.pairEnd_cls, QuasiFunctor.pairEnd_cls, show (F.pairIso i j).val =
        F.mapCohomology₂ i.val j.val from rfl,
        F.mapCohomology₂_mul _ _ _ _ (.inl j.degree), F.mapCohomology₂_mul _ _ _ _ (.inr i.degree),
        h, k])

lemma QuasiFunctor.mapEndClass₂_classOf (F : Bifunctor S T U) (a : DegreeZeroEnd S.underlying x)
    (b : DegreeZeroEnd T.underlying y) :
    F.mapEndClass₂ (S.classOf a) (T.classOf b) = U.classOf (F.pairEnd a b) := rfl

lemma QuasiFunctor.mapEndClass_left (F : Bifunctor S T U) (y t) :
    (F.left y).mapEndClass t = F.mapEndClass₂ t (T.idClass y) := by
  obtain ⟨_, _, rfl⟩ := t.exists_classOf
  unfold idClass
  rw [mapEndClass_classOf, mapEndClass₂_classOf, pairEnd, map_one, mul_one]

lemma QuasiFunctor.mapEndClass_right (F : Bifunctor S T U) (x t) :
    (F.right x).mapEndClass t = F.mapEndClass₂ (S.idClass x) t := by
  obtain ⟨_, _, rfl⟩ := t.exists_classOf
  unfold idClass
  rw [mapEndClass_classOf, mapEndClass₂_classOf, pairEnd, map_one, one_mul]

lemma CohomologyNatIso.mapEndClass₂ {F G : Bifunctor S T U} (h : CohomologyNatIso F G) (t s) :
    F.mapEndClass₂ t s = G.mapEndClass₂ t s := by
  obtain ⟨_, _, rfl⟩ := t.exists_classOf
  obtain ⟨_, _, rfl⟩ := s.exists_classOf

  rw [QuasiFunctor.mapEndClass₂_classOf, QuasiFunctor.mapEndClass₂_classOf, classOf_eq_iff,
      QuasiFunctor.pairEnd_cls, QuasiFunctor.pairEnd_cls]
  exact h.conjugateMaps _

variable {V T' : BundledCategory}

lemma QuasiFunctor.mapEndClass₂_after (G : U ⥤ₕ V) (F : Bifunctor S T U) (t s) :
    (G.after F).mapEndClass₂ t s = G.mapEndClass (F.mapEndClass₂ t s) := by
  obtain ⟨_, _, rfl⟩ := t.exists_classOf
  obtain ⟨_, _, rfl⟩ := s.exists_classOf
  rw [mapEndClass₂_classOf, mapEndClass₂_classOf, mapEndClass_classOf]
  exact classOf_congr (by rw [pairEnd_cls, after_mapCohomology₂, mapEnd_cls, pairEnd_cls])

lemma QuasiFunctor.mapEndClass₂_plug (G : Bifunctor U T' V) (f : S ⥤ₕ U) (g : T ⥤ₕ T') (t s) :
    (G.after (f.tensor g)).mapEndClass₂ t s = G.mapEndClass₂ (f.mapEndClass t)
      (g.mapEndClass s) := by
  obtain ⟨_, _, rfl⟩ := t.exists_classOf
  obtain ⟨_, _, rfl⟩ := s.exists_classOf
  rw [mapEndClass₂_classOf, mapEndClass_classOf, mapEndClass_classOf, mapEndClass₂_classOf]
  exact classOf_congr (by rw [pairEnd_cls, pairEnd_cls, after_mapCohomology₂, tensor_mapCohomology₂]; rfl)

def scalarClass (S : BundledCategory) (x : S) (a : ℂ) := S.classOf (x := x) (algebraMap ℂ _ a)

lemma scalarClass_eq {S : BundledCategory} {x y : S} (h : S.Isomorphic x y) (a : ℂ) :
    S.scalarClass x a = S.scalarClass y a := by
  unfold scalarClass
  rw [classOf_circuit h.some, h.some.conjugateEnd.commutes]

lemma QuasiFunctor.scalarClass {S T : BundledCategory} (f : S ⥤ₕ T) (x a) :
    f.mapEndClass (S.scalarClass x a) = T.scalarClass (f.obj x) a := by
  unfold BundledCategory.scalarClass
  rw [mapEndClass_classOf, (f.mapEnd x).commutes]

end BundledCategory

end

end OAI.CategoryTheory.BigradedDG.Morita
