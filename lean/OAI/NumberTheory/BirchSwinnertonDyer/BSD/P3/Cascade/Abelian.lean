module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade.Coeff
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.FullSubcategory
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Abelian.Transfer

/-!
# Admissible finite coefficients form an abelian category

Present them as smooth representations on admissible groups
(in the category of abstract representations).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade

open _root_.CategoryTheory CategoryTheory Limits Opposite
open BSD.Common BSD.SharedCat _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex
open Replay

variable {K : Type} [Field K] [NumberField K] [Places K]
  {S : Finset Nat.Primes}
  {R : Type} [CommRing R]

namespace Smooth

open Topology
open scoped ZeroObject

variable (S R) (G : Type) [Group G] [TopologicalSpace G]

abbrev Action := SingleObj G ⥤ Modules R

omit [TopologicalSpace G] in
abbrev see := (evaluation (SingleObj G) (Modules R)).obj (SingleObj.star G)

def prop : ObjectProperty (Action R G) :=
  fun X ↦ Admissible S (X.obj (SingleObj.star G)) ∧
    ∀ x, ∀ᶠ g in 𝓝 (1 : G), X.map (SingleObj.toEnd G g) x = x

local notation "⋆" => SingleObj.star G

variable {S R G}

omit [TopologicalSpace G] in
lemma comm {X Y : Action R G} (f : X ⟶ Y) (g : G) (x : X.obj ⋆) :
    f.app ⋆ (X.map (SingleObj.toEnd G g) x) =
      Y.map (SingleObj.toEnd G g) (f.app ⋆ x) :=
  ConcreteCategory.congr_hom (f.naturality _) x

instance : (prop S R G).IsClosedUnderSubobjects where
  prop_of_mono f _ h := by
    have i := (ModuleCat.mono_iff_injective (f.app ⋆)).mp inferInstance
    refine ⟨h.1.of_injective _ i, fun x ↦ ?_⟩
    filter_upwards [h.2 (f.app ⋆ x)] with g hg
    exact i ((comm f g x).trans hg)

instance : (prop S R G).IsClosedUnderQuotients where
  prop_of_epi f _ h := by
    have i := (ModuleCat.epi_iff_surjective (f.app ⋆)).mp inferInstance
    refine ⟨h.1.of_surjective _ i, fun y ↦ ?_⟩
    obtain ⟨x,rfl⟩ := i y
    filter_upwards [h.2 x] with g hg
    rw [← comm, hg]

instance : (prop S R G).ContainsZero where
  exists_zero := by
    let Z := (0 : Action R G)
    have : Subsingleton (Z.obj ⋆) :=
      ModuleCat.isZero_iff_subsingleton.mp ((see R G).map_isZero (isZero_zero _))
    refine ⟨Z, isZero_zero _, ?_, fun _ ↦ Filter.Eventually.of_forall (fun _ ↦ Subsingleton.elim ..)⟩
    unfold Admissible
    rw [Nat.card_unique]
    exact SupportedOn.one

instance : (prop S R G).IsClosedUnderFiniteProducts := by
  apply ObjectProperty.isClosedUnderFiniteProducts_of_biprod
  intro X Y x y
  let f : X ⊞ Y ⟶ X := biprod.fst
  let q : X ⊞ Y ⟶ Y := biprod.snd
  have dec (v : (X ⊞ Y).obj ⋆) :
      (biprod.inl : X ⟶ X ⊞ Y).app ⋆ (f.app ⋆ v) +
        (biprod.inr : Y ⟶ X ⊞ Y).app ⋆ (q.app ⋆ v) = v :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (biprod.total (X := X) (Y := Y)) ⋆) v
  have i : Function.Injective ((f.app ⋆).hom.prod (q.app ⋆).hom) := by
    intro v w h
    rw [← dec v, ← dec w, show f.app ⋆ v = f.app ⋆ w from congrArg Prod.fst h,
      show q.app ⋆ v = q.app ⋆ w from congrArg Prod.snd h]
  refine ⟨(x.1.prod y.1).of_injective _ i, fun v ↦ ?_⟩
  filter_upwards [x.2 (f.app ⋆ v), y.2 (q.app ⋆ v)] with g a b
  exact i (Prod.ext ((comm f g v).trans a) ((comm q g v).trans b))

omit [TopologicalSpace G] in
abbrev rep (X : Action R G) : Representation R G (X.obj ⋆) where
  toFun g := (X.map (SingleObj.toEnd G g)).hom
  map_one' := congrArg ModuleCat.Hom.hom (X.map_id _)
  map_mul' g h := congrArg ModuleCat.Hom.hom
    (X.map_comp (SingleObj.toEnd G h) (SingleObj.toEnd G g))

abbrev act : CRep R G ⥤ Action R G where
  obj M := {
    obj _ := ModuleCat.of R M
    map g := ModuleCat.ofHom (M.ρ g)
    map_id _ := congrArg ModuleCat.ofHom (map_one M.ρ)
    map_comp g h := congrArg ModuleCat.ofHom (map_mul M.ρ h g)
  }
  map f := {
    app _ := ModuleCat.ofHom f.hom
    naturality _ _ g := ModuleCat.hom_ext (LinearMap.ext (f.comm g))
  }

variable (K S R)

abbrev model : EFin K S R ⥤ (prop S R (GalS K S)).FullSubcategory :=
  (prop _ _ _).lift (EFin.incl K S R ⋙ act)
    (fun M ↦ ⟨EFin.adm M, CRep.eventually_fixed (X := M.obj)⟩)

instance : (model K S R).IsEquivalence where
  faithful := by
    constructor
    intro M N f g h
    exact ObjectProperty.hom_ext _ (CRep.hom_injective
      (congrArg (fun t ↦ (t.hom.app (SingleObj.star _)).hom) h))
  full := by
    constructor
    intro M N u
    exact ⟨⟨⟨(u.hom.app (SingleObj.star _)).hom, comm u.hom,
      continuous_of_discreteTopology⟩⟩, rfl⟩
  essSurj := by
    constructor
    intro X
    refine ⟨⟨CRep.discrete (rep X.obj) X.property.2, ?_⟩, ⟨Iso.refl X⟩⟩
    exact ⟨inferInstance, X.property.1⟩

end Smooth

namespace EFin

variable (K S R)

instance : Abelian (EFin K S R) := by
  have : HasFiniteProducts (EFin K S R) :=
    ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence (Smooth.model K S R)⟩
  exact abelianOfEquivalence (Smooth.model K S R)

/-- Underlying module. -/
abbrev module := incl K S R ⋙ CRep.forgetModule

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

instance : PreservesFiniteLimits (module K S R) :=
  inferInstanceAs (PreservesFiniteLimits
    (Smooth.model K S R ⋙ (Smooth.prop _ _ _).ι ⋙ Smooth.see _ _))

instance : PreservesFiniteColimits (module K S R) :=
  inferInstanceAs (PreservesFiniteColimits
    (Smooth.model K S R ⋙ (Smooth.prop _ _ _).ι ⋙ Smooth.see _ _))

variable {K S R}

lemma short {M N P : EFin K S R} {f : M ⟶ N} {g : N ⟶ P} (h : IsSES f g) :
    ShortSeq f.hom g.hom :=
  have t := h.map (module K S R)
  ⟨t.inj,t.ex,t.surj⟩

lemma strict {M N P : EFin K S R} {f : M ⟶ N} {g : N ⟶ P} (h : IsSES f g) :
    CRep.StrictSES f.hom g.hom :=
  good_range.strict M.property N.property P.property _ _ (short h)

lemma zero_of_sub (M : EFin K S R) (h : Subsingleton M.obj) : IsZero M :=
  (IsZero.iff_id_eq_zero M).mpr (ObjectProperty.hom_ext _ (CRep.hom_ext fun _ ↦ h.elim ..))

end EFin
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Cascade
