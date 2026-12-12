import OAI.CategoryTheory.BigradedDG.Morita.CohomologyIsomorphisms
import OAI.CategoryTheory.BigradedDG.Morita.Kunneth

/-!
Families of compatible one-variable actions describe a multivariable functor and its induced maps on
graded cohomology.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

section
open OAI.Algebra.BigradedComplex BigradedDG
namespace BundledCategory

variable {S T U V : BundledCategory}

abbrev Bifunctor (S T U : BundledCategory) := S.tensorProduct T ⥤ₕ U

abbrev identity (S : BundledCategory) : S ⥤ₕ S := ⟨id, S.underlying.identity⟩

lemma identity_h {x x' : S} (a : S.cohomology x x') : S.identity.mapCohomology a = a := by
  have h := S.underlying.identity.lift_mark a
  change S.one x' ⋄ S.identity.mapCohomology a = a ⋄ S.one x at h
  rw [id_cohomComp, cohomComp_id] at h
  exact h

attribute [local irreducible] Morita.QuasiFunctor.mapCohomology QuasiFunctor.compose
  Morita.QuasiFunctor.tensor toQuasiFunctor IndexedCategory.identity

namespace QuasiFunctor

lemma h_mul (F : S ⥤ₕ T) {x y z} (a : S.cohomology y z) (b : S.cohomology x y) :
    F.mapCohomology (a ⋄ b) = F.mapCohomology a ⋄ F.mapCohomology b :=
      F.underlying.mapCohomology_mul ..

lemma h_one (F : S ⥤ₕ T) (x) :
    F.mapCohomology (S.one x) = T.one (F.obj x) := F.underlying.mapCohomology_one _

abbrev after (G : T ⥤ₕ U) (F : S ⥤ₕ T) : S ⥤ₕ U :=
  ⟨_, F.underlying.compose G.underlying⟩

lemma after_h (G : T ⥤ₕ U) (F : S ⥤ₕ T) {x x'} (a : S.cohomology x x') :
    (G.after F).mapCohomology a = G.mapCohomology (F.mapCohomology a) :=
      F.underlying.compose_h G.underlying a

section Binary
variable (F : Bifunctor S T U)

abbrev obj₂ (x : S) (y : T) : U := F.obj (x, y)

abbrev mapCohomology₂ {x x' : S} {y y' : T} (a : S.cohomology x x') (b : T.cohomology y y') :
    U.cohomology (F.obj₂ x y) (F.obj₂ x' y') :=
  F.mapCohomology (x := (x, y)) (y := (x', y')) (crossProduct a b)

lemma mapCohomology₂_one (x : S) (y : T) : F.mapCohomology₂ (S.one x) (T.one y) = U.one _ :=
  F.h_one (x, y)

variable {x x' x'' : S} {y y' y'' : T}

lemma mapCohomology₂_mul (a : S.cohomology x' x'') (b : T.cohomology y' y'')
    (c : S.cohomology x x') (d : T.cohomology y y') (g : Homogeneous 0 b ∨ Homogeneous 0 c) :
    F.mapCohomology₂ a b ⋄ F.mapCohomology₂ c d = F.mapCohomology₂ (a ⋄ c) (b ⋄ d) := by
  unfold mapCohomology₂
  erw [← F.h_mul, CohomologyIso.tensor_mul a b c d g]

abbrev left (y : T) : S ⥤ₕ U :=
  F.after ⟨fun x => (x, y), toQuasiFunctor (S.underlying.leftFactor T.underlying y)⟩

abbrev right (x : S) : T ⥤ₕ U :=
  F.after ⟨fun y => (x, y), toQuasiFunctor (S.underlying.rightFactor T.underlying x)⟩

lemma left_h (y : T) (a : S.cohomology x x') :
    (F.left y).mapCohomology a = F.mapCohomology₂ a (T.one y) := by
  unfold left
  rw [after_h]
  unfold mapCohomology₂
  apply congrArg
  refine Eq.trans (toQuasiFunctor_cohomology (S.underlying.leftFactor T.underlying y) x x' a) ?_
  obtain ⟨_, _, rfl⟩ := (S.underlying.homComplex x x').surj a
  rfl

lemma right_h (x : S) (b : T.cohomology y y') :
    (F.right x).mapCohomology b = F.mapCohomology₂ (S.one x) b := by
  unfold right
  rw [after_h]
  unfold mapCohomology₂
  apply congrArg
  refine Eq.trans (toQuasiFunctor_cohomology (S.underlying.rightFactor T.underlying x) y y' b) ?_
  obtain ⟨_, _, rfl⟩ := (T.underlying.homComplex y y').surj b
  rfl

lemma pair (a : S.cohomology x x') (b : T.cohomology y y') :
    (F.left y').mapCohomology a ⋄ (F.right x).mapCohomology b = F.mapCohomology₂ a b := by
  rw [left_h, right_h, mapCohomology₂_mul _ _ _ _ _ (.inl (T.underlying.one_degree _)),
      cohomComp_id, id_cohomComp]

lemma commute (a : S.cohomology x x') (b : T.cohomology y y') (gr : Homogeneous 0 a ∨
      Homogeneous 0 b) :
    (F.right x').mapCohomology b ⋄ (F.left y).mapCohomology a = (F.left y').mapCohomology a ⋄
      (F.right x).mapCohomology b := by
  rw [pair, left_h, right_h, mapCohomology₂_mul _ _ _ _ _ gr.symm, id_cohomComp, cohomComp_id]

lemma exchange {a : S.cohomology x x'} {b : T.cohomology y y'} {d e} (ga : Homogeneous d a)
    (gb : Homogeneous e b) :
    (F.right x').mapCohomology b ⋄ (F.left y).mapCohomology a =
      koszulSign e d • ((F.left y').mapCohomology a ⋄ (F.right x).mapCohomology b) := by
  rw [pair, left_h, right_h]
  unfold mapCohomology₂
  erw [← F.h_mul, Kunneth.tensor_mul (S.one x') gb ga (T.one y),
    id_cohomComp a, cohomComp_id b]
  exact map_smul F.mapCohomology _ _

abbrev pairIso (p : S.Iso x x') (q : T.Iso y y') :
    U.Iso (F.obj₂ x y) (F.obj₂ x' y') :=
  (p.tensor q).map F.underlying

lemma isomorphic (p : S.Isomorphic x x') (q : T.Isomorphic y y') :
    U.Isomorphic (F.obj₂ x y) (F.obj₂ x' y') := ⟨F.pairIso p.some q.some⟩

end Binary

lemma after_mapCohomology₂ (G : U ⥤ₕ V) (F : Bifunctor S T U) {x x' y y'}
    (a : S.cohomology x x') (b : T.cohomology y y') :
    (G.after F).mapCohomology₂ a b = G.mapCohomology (F.mapCohomology₂ a b) :=
  G.after_h F _

abbrev tensor (F : S ⥤ₕ U) (G : T ⥤ₕ V) : Bifunctor S T (U.tensorProduct V) :=
  ⟨fun p => (F.obj p.1, G.obj p.2), F.underlying.tensor G.underlying⟩

lemma tensor_mapCohomology₂ (F : S ⥤ₕ U) (G : T ⥤ₕ V) {x x' y y'}
    (a : S.cohomology x x') (b : T.cohomology y y') :
    (F.tensor G).mapCohomology₂ a b = crossProduct (F.mapCohomology a) (G.mapCohomology b) :=
  Kunneth.crossProduct_h F.underlying G.underlying a b

lemma plug_mapCohomology₂ {W : BundledCategory} (H : Bifunctor U V W) (F : S ⥤ₕ U) (G : T ⥤ₕ V)
    {x x' y y'} (a : S.cohomology x x') (b : T.cohomology y y') :
    (H.after (F.tensor G)).mapCohomology₂ a b = H.mapCohomology₂ (F.mapCohomology a)
      (G.mapCohomology b) := by
  rw [after_mapCohomology₂, tensor_mapCohomology₂]

end QuasiFunctor

/-- An isomorphism natural on (total) cohomology. -/
structure CohomologyNatIso (F G : S ⥤ₕ T) where
  app (x : S) : T.Iso (F.obj x) (G.obj x)
  naturality {x y} (a : S.cohomology x y) : CohomologyIso.Square (app x) (app y) (F.mapCohomology a) (G.mapCohomology a)

namespace CohomologyNatIso

variable {F G K : S ⥤ₕ T}

lemma isomorphic (p : CohomologyNatIso F G) (x) : T.Isomorphic (F.obj x) (G.obj x) := ⟨p.app x⟩

lemma nat (p : CohomologyNatIso F G) {x y} (a : S.cohomology x y) :
    (p.app y).val ⋄ F.mapCohomology a = G.mapCohomology a ⋄ (p.app x).val :=
  p.naturality a

def symm (p : CohomologyNatIso F G) : CohomologyNatIso G F :=
  ⟨fun x => (p.app x).symm, fun a => (p.naturality a).symm⟩

def trans (p : CohomologyNatIso F G) (q : CohomologyNatIso G K) : CohomologyNatIso F K :=
  ⟨fun x => (p.app x).trans (q.app x), fun a => (p.naturality a).trans (q.naturality a)⟩

def pre (p : CohomologyNatIso F G) (L : U ⥤ₕ S) : CohomologyNatIso (F.after L) (G.after L) where
  app x := p.app (L.obj x)
  naturality a := by rw [QuasiFunctor.after_h, QuasiFunctor.after_h]; exact p.naturality _

def post (p : CohomologyNatIso F G) (L : T ⥤ₕ U) : CohomologyNatIso (L.after F) (L.after G) where
  app x := (p.app x).map L.underlying
  naturality a := by rw [QuasiFunctor.after_h, QuasiFunctor.after_h]; exact (p.naturality a).map L.underlying

section Bi
variable {A B : Bifunctor S T U} (p : CohomologyNatIso A B)

lemma square₂ {x x' y y'} (a : S.cohomology x x') (b : T.cohomology y y') :
    CohomologyIso.Square (p.app (x, y)) (p.app (x', y')) (A.mapCohomology₂ a b)
      (B.mapCohomology₂ a b) :=
  p.naturality _

def left (y : T) : CohomologyNatIso (A.left y) (B.left y) :=
  p.pre _

def right (x : S) : CohomologyNatIso (A.right x) (B.right x) :=
  p.pre _

end Bi

def shiftedIsoLeft (A : Bifunctor S T U) {y y'} (e : T.Iso y y') :
    CohomologyNatIso (A.left y) (A.left y') :=
  ⟨fun x => e.map (A.right x).underlying, fun a => A.commute a _ (.inr e.degree)⟩

private def markChart (G : S ⥤ₕ T) (x : S) (y : T) :
    CohomologyMap (T.homComplex y (G.obj x)) (G.underlying.bimodule.c x y) :=
  .atLeft (G.underlying.bimodule.pairRight ..) (G.underlying.degree_mark x)

private def inducedHom (F G : S ⥤ₕ T) (d : DerivedEquivalence F.underlying.bimodule
      G.underlying.bimodule) (x : S) :
    T.cohomology (F.obj x) (G.obj x) :=
  (markChart G x _).inv (G.underlying.universal ..) (d.cohomMap (F.underlying.mark x))

private lemma inducedHom_degree (d : DerivedEquivalence F.underlying.bimodule G.underlying.bimodule)
    (x) :
    Homogeneous 0 (inducedHom F G d x) :=
  ((markChart G x _).inv (G.underlying.universal ..)).map_degree (d.cohomMap.map_degree
      (F.underlying.degree_mark x))

private lemma app_inducedHom (d : DerivedEquivalence F.underlying.bimodule G.underlying.bimodule)
    (x) :
    G.underlying.mark x ◁ inducedHom F G d x = d.cohomMap (F.underlying.mark x) :=
  (markChart G x _).apply_inv (G.underlying.universal ..) _

private def inducedComparison (d : DerivedEquivalence F.underlying.bimodule G.underlying.bimodule) :
    F.underlying.Comparison G.underlying (inducedHom F G d) :=
  ⟨d, fun x => (app_inducedHom d x).symm⟩

/-- Comparison induced by the derived equivalence (on representatives). -/
def ofDerivedIso (F G : S ⥤ₕ T) (d : DerivedEquivalence F.underlying.bimodule
      G.underlying.bimodule) :
    CohomologyNatIso F G where
  app x := ⟨_, inducedHom_degree d x, _, inducedHom_degree d.symm x, by
    constructor
    · apply (G.underlying.universal ..).injective
      dsimp only
      rw [← rightAction_assoc, app_inducedHom, ← d.rightAction, app_inducedHom, Zigzag.apply_symm,
          rightAction_one]
    · apply (F.underlying.universal ..).injective
      dsimp only
      rw [← rightAction_assoc, app_inducedHom, ← d.symm.rightAction, app_inducedHom, Zigzag.symm_apply, rightAction_one]⟩
  naturality a := ((inducedComparison d).nat a).symm

lemma ofDerivedIso_mark (d : DerivedEquivalence F.underlying.bimodule G.underlying.bimodule) (x) :
    G.underlying.mark x ◁ ((ofDerivedIso F G d).app x).val = d.cohomMap (F.underlying.mark x) :=
  app_inducedHom d x

end CohomologyNatIso
end BundledCategory
end

open OAI.Algebra.BigradedComplex BigradedDG

variable {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J}

def degreeZeroSubalgebra (A : IndexedCategory I) (x : I) : Subalgebra ℂ (CohomologyEnd A x) where
  carrier := {a | Homogeneous 0 a.val}
  mul_mem' ha hb := zero_add (0 : Degree) ▸ Homogeneous.mul ha hb
  add_mem' ha hb := Homogeneous.add ha hb
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (A.one_degree x).smul c

abbrev DegreeZeroEnd (A : IndexedCategory I) (x : I) : Type := degreeZeroSubalgebra A x

namespace DegreeZeroEnd
variable {x : I}

abbrev cls (a : DegreeZeroEnd A x) : A.cohomHom x x := a.val.val

lemma gr (a : DegreeZeroEnd A x) : Homogeneous 0 a.cls := a.property

lemma unique {a b : DegreeZeroEnd A x} (h : a.cls = b.cls) : a = b :=
  Subtype.ext h

lemma mul_cls (a b : DegreeZeroEnd A x) : (a*b).cls = a.cls ⋄ b.cls := rfl

lemma one_cls : (1 : DegreeZeroEnd A x).cls = A.one x := rfl

end DegreeZeroEnd

attribute [local irreducible] QuasiFunctor.mapCohomology QuasiFunctor.compose QuasiFunctor.tensor

def QuasiFunctor.onEnd₀ {f : I → J} (F : QuasiFunctor A B f) (x) :
    DegreeZeroEnd A x →ₐ[ℂ] DegreeZeroEnd B (f x) :=
  ((F.onEnd x).comp (degreeZeroSubalgebra A x).val).codRestrict _
    fun a => F.mapCohomology.map_degree a.property

def CohomologyIso.conjugateEnd {x y : I} (p : CohomologyIso A x y) :
    DegreeZeroEnd A x →ₐ[ℂ] DegreeZeroEnd A y :=
  let f : CohomologyEnd A x →ₐ[ℂ] CohomologyEnd A y :=
    AlgHom.ofLinearMap (p.transportHom p).toLinearMap p.transportHom_one (p.transportHom_mul p p)
  (f.comp (degreeZeroSubalgebra A x).val).codRestrict _ fun a => (p.transportHom p).map_degree
    a.property

lemma CohomologyIso.conjugateEnd_square {x y : I} (p : CohomologyIso A x y)
    (a : DegreeZeroEnd A x) :
    Square p p a.cls (p.conjugateEnd a).cls :=
  p.transportHom_square p a.cls

namespace BundledCategory
variable {S T : BundledCategory}

abbrev QuasiFunctor.mapEnd (F : S ⥤ₕ T) (x) :
    DegreeZeroEnd S.underlying x →ₐ[ℂ] DegreeZeroEnd T.underlying (F.obj x) :=
  F.underlying.onEnd₀ x

lemma QuasiFunctor.mapEnd_cls (F : S ⥤ₕ T) (x) (a : DegreeZeroEnd S.underlying x) :
    (F.mapEnd x a).cls = F.mapCohomology a.cls := rfl

def IsCentral (S : BundledCategory) (z : ∀ x, DegreeZeroEnd S.underlying x) : Prop :=
  ∀ ⦃x y⦄ (a : S.cohomology x y), (z y).cls ⋄ a = a ⋄ (z x).cls

private def centerSubalg (S : BundledCategory) :
    Subalgebra ℂ (∀ x, DegreeZeroEnd S.underlying x) where
  carrier := {z | S.IsCentral z}
  mul_mem' := by
    intro z w h k x y a
    change ((z y).cls ⋄ (w y).cls) ⋄ a = a ⋄ (z x).cls ⋄ (w x).cls
    rw [cohomComp_assoc, k a, ← cohomComp_assoc, h a, cohomComp_assoc]
  add_mem' := by
    intro z w h k x y a
    change ((z y).cls + (w y).cls) ⋄ a = a ⋄ ((z x).cls + (w x).cls)
    rw [map_add, LinearMap.add_apply, map_add, h a, k a]
  algebraMap_mem' := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one]
    intro x y a
    change (c • S.one y) ⋄ a = a ⋄ (c • S.one x)
    rw [map_smul, LinearMap.smul_apply, map_smul, id_cohomComp, cohomComp_id]

def Center (S : BundledCategory) : Type := centerSubalg S

namespace Center

def mk (z : ∀ x, DegreeZeroEnd S.underlying x) (natural : S.IsCentral z) : S.Center :=
  ⟨z, natural⟩

def «at» (z : S.Center) (x) : DegreeZeroEnd S.underlying x := z.val x

abbrev cls (z : S.Center) (x) : S.cohomology x x := (z.at x).cls

lemma gr (z : S.Center) (x) : Homogeneous 0 (z.cls x) := (z.at x).gr

lemma nat (z : S.Center) {x y} (a : S.cohomology x y) :
    z.cls y ⋄ a = a ⋄ z.cls x := z.property a

lemma unique {z w : S.Center} (h : ∀ x, z.cls x = w.cls x) : z = w :=
  Subtype.ext <| funext fun x => DegreeZeroEnd.unique (h x)

lemma square (z : S.Center) {x y} (p : S.Iso x y) :
    CohomologyIso.Square p p (z.cls x) (z.cls y) :=
  (z.nat p.val).symm

/-- Can ignore conjugation on the way *to* a central scalar. -/
lemma contra (z : S.Center) {x y} (p : S.Iso x y) {a}
    (h : CohomologyIso.Square p p a (z.cls y)) : a = z.cls x :=
  h.symm.unique (z.square p).symm

lemma at_retract (z : S.Center) {x y} (i : S.cohomology x y) (r : S.cohomology y x)
    (h : r ⋄ i = S.one x) : r ⋄ z.cls y ⋄ i = z.cls x := by
  rw [z.nat, ← cohomComp_assoc, h, id_cohomComp]

instance : CommRing S.Center :=
  { (inferInstanceAs (Ring (centerSubalg S)) : Ring S.Center) with
    mul_comm z w := unique fun x => nat z (cls w x) }

instance : Algebra ℂ S.Center :=
  inferInstanceAs (_root_.Algebra ℂ (centerSubalg S))

def proj (S : BundledCategory) (x : S) : S.Center →ₐ[ℂ] DegreeZeroEnd S.underlying x :=
  (Pi.evalAlgHom ℂ _ x).comp (centerSubalg S).val

variable {R : Type*} [Semiring R] [_root_.Algebra ℂ R]
variable (f : ∀ x, R →ₐ[ℂ] DegreeZeroEnd S.underlying x)
variable (natural : ∀ r, S.IsCentral (fun x => f x r))

def lift : R →ₐ[ℂ] S.Center :=
  (AlgHom.pi f).codRestrict (centerSubalg S) natural

lemma unit_iff (z : S.Center) :
    IsUnit z ↔ ∀ x, IsUnit (z.at x) := by
  refine ⟨fun h x => h.map (proj S x), fun h => ?_⟩
  have hinv (x) : ∃ a, z.at x * a = 1 ∧ a * z.at x = 1 :=
    isUnit_iff_exists.mp (h x)
  choose b hb kb using hinv
  have hmul (x) : z.cls x ⋄ (b x).cls = S.one x := congrArg DegreeZeroEnd.cls (hb x)
  have kmul (x) : (b x).cls ⋄ z.cls x = S.one x := congrArg DegreeZeroEnd.cls (kb x)
  have nat : S.IsCentral b := by
    intro x y a
    calc
      _ = (b y).cls ⋄ a ⋄ z.cls x ⋄ (b x).cls := by rw [hmul,cohomComp_id]
      _ = _ := by rw [← cohomComp_assoc a,← z.nat,cohomComp_assoc,← cohomComp_assoc,kmul,id_cohomComp]
  exact isUnit_iff_exists.mpr ⟨mk b nat, unique hmul, unique kmul⟩

end Center
end BundledCategory

lemma DegreeZeroEnd.inverse_gr {x y : I} {a : A.cohomHom x y} {b}
    (h : AreInverses a b) (g : Homogeneous 0 a) : Homogeneous 0 b := by
  let f : CohomologyMap (A.homComplex y x) (A.homComplex y y) := .atLeft (A.compPair ..) g
  have bij : Function.Bijective f :=
    Function.bijective_iff_has_inverse.mpr ⟨fun t => b ⋄ t,
      fun t => show b ⋄ a ⋄ t = t by rw [← cohomComp_assoc,h.2,id_cohomComp],
      fun t => show a ⋄ b ⋄ t = t by rw [← cohomComp_assoc,h.1,id_cohomComp]⟩
  have w : Homogeneous 0 (f b) := by
    change Homogeneous 0 (a ⋄ b); rw [h.1]; exact A.one_degree y
  exact f.inv_apply bij b ▸ (f.inv bij).map_degree w

lemma DegreeZeroEnd.unit_iff_invH {x : I} (a : DegreeZeroEnd A x) :
    IsUnit a ↔ IsInvertible a.cls := by
  refine ⟨fun h => invertible_iff_isUnit _ |>.mpr <| h.map (degreeZeroSubalgebra A x).val, ?_⟩
  rintro ⟨b, h⟩
  exact isUnit_iff_exists.mpr
    ⟨⟨b, inverse_gr h a.gr⟩, Subtype.ext h.1, Subtype.ext h.2⟩

lemma DegreeZeroEnd.unit_iff {x : I} (a : DegreeZeroEnd A x) :
    IsUnit a ↔ IsUnit a.val :=
  (unit_iff_invH a).trans (invertible_iff_isUnit _)

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open OAI.Algebra.BigradedComplex BigradedDG
attribute [local irreducible] QuasiFunctor.mapCohomology QuasiFunctor.compose QuasiFunctor.tensor
  Bimodule.comp

namespace BundledCategory

structure Multimap {I : Type} (S : I → BundledCategory) (U : BundledCategory)
    (f : (∀ i, S i) → U) where
  map {x y : ∀ i, S i} (a : ∀ i, (S i).cohomology (x i) (y i)) : U.cohomology (f x) (f y)

variable {I : Type} {S : I → BundledCategory} {U : BundledCategory} {f : (∀ i, S i) → U}

namespace Multimap

section
/-- A homogeneous class in homological degree zero. -/
def HomologicalZero {X : Cochain} (a : Cohomology X) : Prop := ∃ d, Homogeneous (0, d) a

variable {x y z : ∀ i, S i}

def SingleActive (a : ∀ i, (S i).cohomology (x i) (y i)) : Prop :=
  {i | ¬ HomologicalZero (a i)}.Subsingleton

def CommonActive (a : ∀ i, (S i).cohomology (y i) (z i)) (b : ∀ i, (S i).cohomology (x i) (y i)) :
    Prop :=
  {i | ¬ (HomologicalZero (a i) ∧ HomologicalZero (b i))}.Subsingleton

lemma singleActive_homologicalZero {a : ∀ i, (S i).cohomology (x i) (y i)}
    (h : ∀ i, HomologicalZero (a i)) :
    SingleActive a :=
  fun _ hap => (hap (h _)).elim

lemma singleActive_at (i : I) {a : ∀ i, (S i).cohomology (x i) (y i)}
    (h : ∀ j, j ≠ i → HomologicalZero (a j)) : SingleActive a :=
  fun _ hj _ hk => (Classical.byContradiction (fun hji => hj (h _ hji))).trans
    (Classical.byContradiction (fun hki => hk (h _ hki))).symm

lemma commonActive_homologicalZero {a : ∀ i, (S i).cohomology (y i) (z i)}
    {b : ∀ i, (S i).cohomology (x i) (y i)}
    (ga : ∀ i, HomologicalZero (a i)) (gb : ∀ i, HomologicalZero (b i)) : CommonActive a b :=
  fun _ hap => (hap ⟨ga _, gb _⟩).elim

lemma SingleActive.commonActive_left {a : ∀ i, (S i).cohomology (y i) (z i)}
    {b : ∀ i, (S i).cohomology (x i) (y i)}
    (ha : SingleActive a) (gb : ∀ i, HomologicalZero (b i)) : CommonActive a b :=
  fun _ hi _ hj => ha (fun h => hi ⟨h, gb _⟩) (fun h => hj ⟨h, gb _⟩)

lemma SingleActive.commonActive_right {a : ∀ i, (S i).cohomology (y i) (z i)}
    {b : ∀ i, (S i).cohomology (x i) (y i)}
    (hb : SingleActive b) (ga : ∀ i, HomologicalZero (a i)) : CommonActive a b :=
  fun _ hi _ hj => hb (fun h => hi ⟨ga _, h⟩) (fun h => hj ⟨ga _, h⟩)

lemma singleActive_zero {a : ∀ i, (S i).cohomology (x i) (y i)} (g : ∀ i, Homogeneous 0 (a i)) :
    SingleActive a :=
  singleActive_homologicalZero fun i => ⟨0, g i⟩

lemma commonActive_zero {a : ∀ i, (S i).cohomology (y i) (z i)}
    {b : ∀ i, (S i).cohomology (x i) (y i)}
    (ga : ∀ i, Homogeneous 0 (a i)) (gb : ∀ i, Homogeneous 0 (b i)) : CommonActive a b :=
  commonActive_homologicalZero (fun i => ⟨0, ga i⟩) (fun i => ⟨0, gb i⟩)

end

structure FixSlots (S : I → BundledCategory) (i : I) where
  args : S i → ∀ j, S j
  send {x y} (a : (S i).cohomology x y) : ∀ j, (S j).cohomology (args x j) (args y j)
  activeSlot {x y} (a : (S i).cohomology x y) : BundledHom.ofHom (send a i) = BundledHom.ofHom a
  otherSlots (j) (h : j ≠ i) : ∃ z : S j, ∀ {x y} (a : (S i).cohomology x y),
    BundledHom.ofHom (send a j) = BundledHom.id z

namespace FixSlots
variable {i : I}

lemma singleActive (k : FixSlots S i) {x y} (a : (S i).cohomology x y) :
    SingleActive (k.send a) := by
  apply singleActive_at i
  intro j hji
  obtain ⟨z, h⟩ := k.otherSlots j hji
  change HomologicalZero (BundledHom.ofHom (k.send a j)).val
  rw [h a]
  exact ⟨0, (S j).underlying.one_degree _⟩

def single (S : Unit → BundledCategory) : FixSlots S () where
  args x _ := x
  send a _ := a
  activeSlot _ := rfl
  otherSlots _ h := (h rfl).elim

private def translate {U : BundledCategory} {x y x' y' : U}
    (ex : x' = x) (ey : y' = y) (a : U.cohomology x y) : U.cohomology x' y' :=
  ex.symm ▸ ey.symm ▸ a

private lemma translate_bundledHom {U : BundledCategory} {x y x' y' : U}
    (ex : x' = x) (ey : y' = y) (a : U.cohomology x y) :
    BundledHom.ofHom (translate ex ey a) = BundledHom.ofHom a := by cases ex; cases ey; rfl

private def sendUpdate [DecidableEq I] (x : ∀ i, S i) (i : I)
    {y z} (a : (S i).cohomology y z) (j : I) :
    (S j).cohomology (Function.update x i y j) (Function.update x i z j) :=
  if h : j = i then
    h.symm ▸ translate (Function.update_self ..) (Function.update_self ..) a
  else
    translate (Function.update_of_ne h _ _) (Function.update_of_ne h _ _) ((S j).one (x j))

def update [DecidableEq I] (x : ∀ i, S i) (i : I) : FixSlots S i where
  args := Function.update x i
  send a := sendUpdate x i a
  activeSlot a := by unfold sendUpdate; rw [dite_eq_left rfl]; exact translate_bundledHom ..
  otherSlots j h := ⟨x j, fun a => by unfold sendUpdate; rw [dite_eq_right h]; exact translate_bundledHom ..⟩

end FixSlots

/-- An isomorphism natural on `SingleActive` tuples. -/
structure PartialNatIso {f' : (∀ i, S i) → U}
    (s : Multimap S U f) (t : Multimap S U f') where
  app x : U.Iso (f x) (f' x)
  square {x y : ∀ i, S i} (a : ∀ i, (S i).cohomology (x i) (y i)) (ha : SingleActive a) :
    CohomologyIso.Square (app x) (app y) (s.map a) (t.map a)

namespace PartialNatIso

variable {g h : (∀ i, S i) → U} {s : Multimap S U f} {t : Multimap S U g} {u : Multimap S U h}

lemma isomorphic (m : PartialNatIso s t) (x) : U.Isomorphic (f x) (g x) := ⟨m.app x⟩

end PartialNatIso

variable {V : BundledCategory}

abbrev proj (S : I → BundledCategory) (i : I) :
    Multimap S (S i) (fun x => x i) where
  map a := a i

abbrev post (s : Multimap S U f) (p : U ⥤ₕ V) :
    Multimap S V (fun x => p.obj (f x)) where
  map a := p.mapCohomology (s.map a)

abbrev pre {S' : I → BundledCategory} (s : Multimap S U f) (p : ∀ i, S' i ⥤ₕ S i) :
    Multimap S' U (fun x => f (fun i => (p i).obj (x i))) where
  map a := s.map (fun i => (p i).mapCohomology (a i))

abbrev subst {J : I → Type} {K : Type} {T : K → BundledCategory} (s : Multimap S U f)
    (r : ∀ i, J i → K)
    {g : ∀ i, (∀ j, T (r i j)) → S i}
    (t : ∀ i, Multimap (fun j => T (r i j)) (S i) (g i)) :
    Multimap T U (fun x => f (fun i => g i (fun j => x (r i j)))) where
  map a := s.map (fun i => (t i).map (fun j => a (r i j)))

end Multimap

open Multimap

structure GradedMultimap {I : Type} (S : I → BundledCategory) (U : BundledCategory)
    (f : (∀ i, S i) → U)
    extends Multimap S U f where
  map_one (x : ∀ i, S i) : map (fun i => (S i).one (x i)) = U.one _
  gr_sum {x y : ∀ i, S i} {a : ∀ i, (S i).cohomology (x i) (y i)}
    (ha : SingleActive a) (d : I → Degree) (hd : ∀ i, Homogeneous (d i) (a i)) :
    Homogeneous (∑ᶠ i, d i) (map a)
  map_mul {x y z : ∀ i, S i} (a : ∀ i, (S i).cohomology (y i) (z i)) (b : ∀ i, (S i).cohomology (x i) (y i))
    (h : CommonActive a b) :
    map (fun i => a i ⋄ b i) = map a ⋄ map b
  arrow {i} (k : FixSlots S i) : Morita.QuasiFunctor (S i).underlying U.underlying (fun x => f (k.args x))
  arrow_h {i} (k : FixSlots S i) {x y} (a : (S i).cohomology x y) :
    (arrow k).mapCohomology a = map (k.send a)

namespace GradedMultimap

variable (s : GradedMultimap S U f)

lemma gr {x y : ∀ i, S i} {a : ∀ i, (S i).cohomology (x i) (y i)} (ha : ∀ i, Homogeneous 0 (a i)) :
    Homogeneous 0 (s.map a) := by
  simpa only [finsum_zero] using s.gr_sum (singleActive_zero ha) (fun _ => 0) ha

def iso {x y : ∀ i, S i} (e : ∀ i, (S i).Iso (x i) (y i)) : U.Iso (f x) (f y) where
  val := s.map (fun i => (e i).val)
  degree := s.gr (fun i => (e i).degree)
  inv := s.map (fun i => (e i).inv)
  inv_degree := s.gr (fun i => (e i).inv_degree)
  inverse_laws := by
    constructor
    · rw [← s.map_mul _ _ (commonActive_zero (fun i => (e i).degree) (fun i => (e i).inv_degree))]
      simp only [fun i => (e i).inverse_laws.1]
      exact s.map_one _
    · rw [← s.map_mul _ _ (commonActive_zero (fun i => (e i).inv_degree) (fun i => (e i).degree))]
      simp only [fun i => (e i).inverse_laws.2]
      exact s.map_one _

include s in
lemma isomorphic {x y : ∀ i, S i} (h : ∀ i, (S i).Isomorphic (x i) (y i)) :
    U.Isomorphic (f x) (f y) :=
  ⟨s.iso (fun i => (h i).some)⟩

abbrev focus {i} (k : FixSlots S i) : S i ⥤ₕ U :=
  ⟨fun x => f (k.args x), s.arrow k⟩

lemma focus_h {i} (k : FixSlots S i) {x y} (a : (S i).cohomology x y) :
    (s.focus k).mapCohomology a = s.map (k.send a) :=
  s.arrow_h k a

abbrev unary {S : Unit → BundledCategory} {f} (s : GradedMultimap S U f) : S () ⥤ₕ U :=
  s.focus (.single S)

lemma unary_h {S : Unit → BundledCategory} {f} (s : GradedMultimap S U f)
    {x y} (a : (S ()).cohomology x y) :
    s.unary.mapCohomology a = s.map (x := fun _ => x) (y := fun _ => y) (fun _ => a) :=
  s.focus_h (.single S) a

end GradedMultimap

def Multimap.PartialNatIso.focus {g} {s : GradedMultimap S U f} {t : GradedMultimap S U g}
    (m : PartialNatIso s.toMultimap t.toMultimap) {i} (k : FixSlots S i) :
    CohomologyNatIso (s.focus k) (t.focus k) where
  app x := m.app (k.args x)
  naturality a := by rw [GradedMultimap.focus_h, GradedMultimap.focus_h]; exact m.square _ (k.singleActive a)

end BundledCategory

end

end OAI.CategoryTheory.BigradedDG.Morita
