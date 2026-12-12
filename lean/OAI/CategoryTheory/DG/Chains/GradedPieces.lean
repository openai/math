import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.RingTheory.Flat.CategoryTheory
import OAI.CategoryTheory.BigradedDG.SymmetricMonoidal

/-!
Bigraded complexes are identified with families of graded pieces and differentials of bidegree
(1,0).
-/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory MonoidalCategory OAI.Algebra.BigradedComplex BigradedDG DGCat

open Limits
namespace Chains

variable {X Y Z : Cochain}

instance : FunLike (X ⟶ Y) X Y :=
  inferInstanceAs (FunLike (Hom X Y) _ _)

instance : LinearMapClass (X ⟶ Y) ℂ X Y where
  map_add f := f.map.map_add
  map_smulₛₗ f := f.map.map_smulₛₗ

lemma map_apply (f : X ⟶ Y) (x : X) : f.map x = f x := rfl

lemma id_apply (x : X) : (𝟙 X) x = x := rfl

lemma comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := rfl

lemma app_eq (x : X) {f g : X ⟶ Y} (h : f = g) :
    f x = g x := by rw [h]

private def addHom (f g : X ⟶ Y) : X ⟶ Y where
  map := f.map + g.map
  preservesDegree _ _ h := (Y.G _).add_mem (f.preservesDegree h) (g.preservesDegree h)
  comm x := by rw [LinearMap.add_apply,f.comm,g.comm,LinearMap.add_apply,map_add]

private def negHom (f : X ⟶ Y) : X ⟶ Y where
  map := -f.map
  preservesDegree _ _ h := (Y.G _).neg_mem (f.preservesDegree h)
  comm x := by rw [LinearMap.neg_apply,f.comm,LinearMap.neg_apply,map_neg]

private def subHom (f g : X ⟶ Y) : X ⟶ Y := CochainMap.sub f g

section
local instance : Zero (X ⟶ Y) := inferInstanceAs (Zero (Hom X Y))
local instance : Add (X ⟶ Y) := ⟨addHom⟩
local instance : Neg (X ⟶ Y) := ⟨negHom⟩
private abbrev homAdd (X Y : Cochain) : AddCommGroup (X ⟶ Y) where
  add := addHom
  zero := (0 : Hom X Y)
  neg := negHom
  sub := subHom
  add_assoc f g h := DFunLike.ext _ _ fun x => add_assoc (f x) (g x) (h x)
  zero_add f := DFunLike.ext _ _ fun x => zero_add (f x)
  add_zero f := DFunLike.ext _ _ fun x => add_zero (f x)
  neg_add_cancel f := DFunLike.ext _ _ fun x => neg_add_cancel (f x)
  sub_eq_add_neg f g := DFunLike.ext _ _ fun x => sub_eq_add_neg (f x) (g x)
  add_comm f g := DFunLike.ext _ _ fun x => add_comm (f x) (g x)
  nsmul := nsmulRec
  zsmul := zsmulRec

end

instance : Preadditive Cochain where
  homGroup := homAdd
  add_comp _ _ _ f g h := DFunLike.ext _ _ fun x => map_add h (f x) (g x)
  comp_add _ _ _ _ _ _ := DFunLike.ext _ _ fun _ => rfl

lemma zero_apply (x : X) : (0 : X ⟶ Y) x = 0 := rfl

lemma add_apply (f g : X ⟶ Y) (x : X) : (f + g) x = f x + g x := rfl

end Chains

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory MonoidalCategory OAI.Algebra.BigradedComplex BigradedDG DGCat

open Limits
namespace Chains

set_option backward.isDefEq.respectTransparency false

abbrev Vect := ModuleCat.{0} ℂ

abbrev Shape := ComplexShape.up' step

abbrev GradedPieces := HomologicalComplex Vect Shape

/-- Evaluate in a single bidegree. -/
@[implicit_reducible]
def graded (i : Degree) : Cochain ⥤ Vect where
  obj X := ModuleCat.of ℂ (X.G i)
  map f := ModuleCat.ofHom (f.map.restrict fun _ h => f.preservesDegree h)
  map_id _ := rfl
  map_comp _ _ := rfl

section
variable (X : Cochain) (i j k : Degree)

/-- Differential between single bidegrees. -/
def differential : (graded i).obj X ⟶ (graded j).obj X :=
  if h : i + step = j then ModuleCat.ofHom
    (X.d.restrict fun _ hx => X.cx.d_mem_component h.symm hx)
  else 0

lemma differential_apply (h : Shape.Rel i j) (x : X.G i) :
    differential X i j x = (⟨X.d x.val, X.cx.d_mem_component (Eq.symm h) x.2⟩ : X.G j) := by
  rw [differential, dite_eq_left (show i+step = j from h)]
  rfl

@[implicit_reducible]
def toGradedPieces : GradedPieces where
  X i := (graded i).obj X
  d := differential X
  shape i j h := dite_eq_right h
  d_comp_d' i j k h h' := by
    ext x
    rw [ModuleCat.comp_apply, differential_apply _ _ _ h, differential_apply _ _ _ h']
    exact Subtype.ext (X.dd _)

end

@[implicit_reducible]
def split : Cochain ⥤ GradedPieces where
  obj := toGradedPieces
  map {X Y} f := {
    f i := (graded i).map f
    comm' i j h := by
      ext (x : X.G i)
      change differential Y i j ((graded i).map f x) =
        (graded j).map f (differential X i j x)
      rw [differential_apply _ _ _ h, differential_apply _ _ _ h]
      exact Subtype.ext (f.comm x.val).symm
    }
  map_id _ := rfl
  map_comp _ _ := rfl

instance : split.Faithful where
  map_injective {X Y f g} h := by
    apply DFunLike.ext
    intro x
    induction x using X.cx.toGrading.induction with
    | A _ _ hx hy => rw [map_add,map_add,hx,hy]
    | H i x hx =>
      exact congrArg (fun k : split.obj X ⟶ split.obj Y => (show Y.G i from HomologicalComplex.Hom.f
            k i
        (show X.G i from ⟨x, hx⟩)).val) h

def sumPieces {X : Cochain} {M : Type} [AddCommGroup M] [Module ℂ M]
    (f : ∀ i, X.G i →ₗ[ℂ] M) : X →ₗ[ℂ] M :=
  X.cx.sumMaps fun i => (f i).comp ((X.cx.proj i).codRestrict _
    fun _ => LinearMap.mem_range_self ..)

lemma sumPieces_apply {X : Cochain} {M : Type} [AddCommGroup M] [Module ℂ M]
    (f : ∀ i, X.G i →ₗ[ℂ] M) {i x} (h : x ∈ X.G i) :
    sumPieces f x = f i ⟨x, h⟩ := by
  rw [sumPieces, X.cx.toGrading.sumMaps_apply h, LinearMap.comp_apply]
  exact congrArg (f i) (Subtype.ext (X.cx.toGrading.mem_component.mp h))

instance : split.Full where
  map_surjective {X Y} f := by
    let p : X →ₗ[ℂ] Y := sumPieces fun i => (Y.G i).subtype.comp (f.f i).hom
    have eqn (i) (x) (h : x ∈ X.G i) :
        p x = (show Y.G i from f.f i (show X.G i from ⟨x, h⟩)).val :=
      sumPieces_apply _ h
    refine ⟨⟨p, fun i x h => ?_, ?_⟩, ?_⟩
    · rw [eqn i x h]
      exact Subtype.property _
    · intro x
      induction x using X.cx.toGrading.induction with
      | A _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
      | H i x h =>
        rw [eqn _ _ (X.cx.d_mem h), eqn i x h]
        have s := ConcreteCategory.congr_hom (f.comm i (i+step)).symm
          (show X.G i from ⟨x, h⟩)
        change f.f _ (differential X i _ _) = differential Y i _ _ at s
        rw [differential_apply _ _ _ rfl, differential_apply _ _ _ rfl] at s
        exact congrArg Subtype.val s
    · apply HomologicalComplex.hom_ext; intro i; ext (x : X.G i)
      exact Subtype.ext (eqn i _ x.2)

end Chains

end

end OAI.CategoryTheory.DG

/-! The equivalence `split`. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory MonoidalCategory OAI.Algebra.BigradedComplex BigradedDG DGCat

open Limits
namespace Chains

namespace Assemble

set_option backward.isDefEq.respectTransparency false

open scoped DirectSum
variable (X : GradedPieces)

abbrev V := ⨁ i : Degree, X.X i

def ι (i : Degree) : X.X i →ₗ[ℂ] V X := DirectSum.lof ℂ Degree (fun i => X.X i) i

def π (i : Degree) : V X →ₗ[ℂ] X.X i := DirectSum.component ℂ _ _ i

lemma proj_incl_self (i) (x : X.X i) : π X i (ι X i x) = x := by
  simp [π, ι]

lemma proj_incl_ne (i j) (x : X.X j) (h : i ≠ j) : π X i (ι X j x) = 0 := by
  rw [π, ι, ←LinearMap.comp_apply, DirectSum.component_comp_lof,
    dite_eq_right (Ne.symm h), LinearMap.zero_apply]

@[implicit_reducible]
def levels : Grading ℂ (V X) where
  proj i := (ι X i).comp (π X i)
  proj_idempotent _ _ := by simp [proj_incl_self]
  proj_orthogonal i j x h := by simp [proj_incl_ne, h]
  spans p a g x := by
    induction x using DirectSum.induction_on with
    | zero => exact g 0 0 (map_zero _)
    | add _ _ hu hv => exact a hu hv
    | of i x =>
      change p (ι X i x)
      apply g i
      simp [proj_incl_self]

lemma mem (i) (x : X.X i) : ι X i x ∈ (levels X).component i := by
  rw [Grading.mem_component]
  exact congrArg (ι X i) (proj_incl_self ..)

lemma section_ (i) (x) (hx : x ∈ (levels X).component i) : ι X i (π X i x) = x :=
  ((levels X).mem_component).mp hx

def d : V X →ₗ[ℂ] V X :=
  DirectSum.toModule ℂ _ _ (fun i => (ι X (i+step)).comp (X.d i _).hom)

lemma d_ι (i) (x : X.X i) :
    d X (ι X i x) = ι X (i+step) (X.d i _ x) := by
  rw [d, ι, DirectSum.toModule_lof]
  rfl

@[implicit_reducible]
def chain : Cochain where
  V := V X
  cx := {
    levels X with
    d := d X
    d_sq x := by
      induction x using DirectSum.induction_on with
      | zero => simp
      | add _ _ hu hv => rw [map_add,map_add,hu,hv,add_zero]
      | of i x =>
        change d X (d X (ι X i x)) = 0
        rw [d_ι, d_ι, ← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
        exact map_zero _
    d_mem i x hx := by
      rw [← section_ X i x hx, d_ι]
      exact mem ..
    }

def back (i) : X.X i ≅ (graded i).obj (chain X) where
  hom := ModuleCat.ofHom ((ι X i).codRestrict ((chain X).G i) (mem X i))
  inv := ModuleCat.ofHom ((π X i).comp ((chain X).G i).subtype)
  hom_inv_id := by ext x; exact proj_incl_self ..
  inv_hom_id := by ext (x : (chain X).G i); exact Subtype.ext (section_ _ _ _ x.2)

def iso : X ≅ split.obj (chain X) :=
  HomologicalComplex.Hom.isoOfComponents (back X) (by
    intro i j h
    change i+step = j at h; subst j
    ext x
    change differential (chain X) i _ ((back X i).hom x) = _
    rw [differential_apply _ _ _ rfl]
    exact Subtype.ext (d_ι ..))

end Assemble

instance : split.EssSurj := ⟨fun X => ⟨_, ⟨(Assemble.iso X).symm⟩⟩⟩

instance : split.IsEquivalence where

instance : HasLimits Cochain :=
  ⟨fun _ _ => Adjunction.hasLimitsOfShape_of_equivalence split⟩

instance : HasColimits Cochain :=
  ⟨fun _ _ => Adjunction.hasColimitsOfShape_of_equivalence split⟩

instance : Abelian Cochain := abelianOfEquivalence split

instance (i) : PreservesLimits (graded i) := ⟨@fun J _ =>
  inferInstanceAs (PreservesLimitsOfShape J (split ⋙ HomologicalComplex.eval Vect Shape i))⟩

instance (i) : PreservesColimits (graded i) := ⟨@fun J _ =>
  inferInstanceAs (PreservesColimitsOfShape J (split ⋙ HomologicalComplex.eval Vect Shape i))⟩

end Chains

end

end OAI.CategoryTheory.DG

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory MonoidalCategory OAI.Algebra.BigradedComplex BigradedDG DGCat

open Limits
namespace Chains

set_option backward.isDefEq.respectTransparency false

/-- All vectors. -/
@[implicit_reducible]
def vectors : Cochain ⥤ Vect where
  obj X := ModuleCat.of ℂ X
  map f := ModuleCat.ofHom f.map
  map_id _ := rfl
  map_comp _ _ := rfl

instance : vectors.Faithful where
  map_injective h := DFunLike.ext _ _ fun x => ConcreteCategory.congr_hom h x

@[implicit_reducible] private def grades : Cochain ⥤ Discrete Degree ⥤ Vect :=
  (Discrete.functor graded).flip

private instance : PreservesFiniteLimits grades :=
  preservesFiniteLimits_of_evaluation _ fun i =>
    inferInstanceAs (PreservesFiniteLimits (graded i.as))

private instance : PreservesColimits grades :=
  preservesColimits_of_evaluation _ fun i =>
    inferInstanceAs (PreservesColimits (graded i.as))

private def sumOfPieces (X : Cochain) : Cocone (grades.obj X) where
  pt := vectors.obj X
  ι := {
    app i := ModuleCat.ofHom (X.G i.as).subtype
    naturality := by
      rintro ⟨i⟩ ⟨j⟩ f
      obtain rfl := show i = j from Discrete.eq_of_hom f
      rw [show f = 𝟙 _ from Subsingleton.elim ..,
        CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    }

private def sumColimit (X : Cochain) : IsColimit (sumOfPieces X) where
  desc s := ModuleCat.ofHom
    (sumPieces (X := X) fun i => (s.ι.app ⟨i⟩).hom)
  fac s i := by
    ext (x : X.G i.as)
    exact sumPieces_apply _ x.2
  uniq s m hm := by
    ext (x : X)
    induction x using X.cx.toGrading.induction with
    | A x y hx hy => rw [map_add,map_add,hx,hy]
    | H i x hx =>
      let k : ∀ i, X.G i →ₗ[ℂ] s.pt := fun i => (s.ι.app ⟨i⟩).hom
      exact (ConcreteCategory.congr_hom (hm ⟨i⟩) (show X.G i from ⟨x, hx⟩)).trans
        (sumPieces_apply (X := X) (M := s.pt) k hx).symm

private def sumIso : grades ⋙ colim ≅ vectors :=
  NatIso.ofComponents (fun X => IsColimit.coconePointUniqueUpToIso
    (colimit.isColimit _) (sumColimit X))
    (by
      intro X Y f
      change colimMap (grades.map f) ≫ colimit.desc _ (sumOfPieces Y) =
        colimit.desc _ (sumOfPieces X) ≫ vectors.map f
      apply colimit.hom_ext; intro i
      rw [ι_colimMap_assoc, colimit.ι_desc, colimit.ι_desc_assoc]
      rfl)

instance : PreservesFiniteLimits vectors :=
  preservesFiniteLimits_of_natIso sumIso

instance : PreservesColimits vectors :=
  preservesColimits_of_natIso sumIso

instance : ReflectsColimits vectors :=
  ⟨@fun _ _ => reflectsColimitsOfShape_of_reflectsIsomorphisms⟩

instance : ReflectsFiniteLimits vectors :=
  ⟨fun _ _ _ => reflectsLimitsOfShape_of_reflectsIsomorphisms⟩

instance : AB5 Cochain where
  ofShape J _ _ :=
    HasExactColimitsOfShape.domain_of_functor J vectors

instance : AB4 Cochain where
  ofShape J :=
    HasExactColimitsOfShape.domain_of_functor (Discrete J) vectors

variable {X Y : Cochain}

lemma mono_iff (f : X ⟶ Y) : Mono f ↔ Function.Injective f :=
  Iff.trans (show Mono f ↔ Mono (vectors.map f) from
    ⟨fun _ => inferInstance, vectors.mono_of_mono_map⟩)
    (ModuleCat.mono_iff_injective _)

lemma epi_iff (f : X ⟶ Y) : Epi f ↔ Function.Surjective f :=
  Iff.trans (show Epi f ↔ Epi (vectors.map f) from
    ⟨fun _ => inferInstance, vectors.epi_of_epi_map⟩)
    (ModuleCat.epi_iff_surjective _)

lemma iso_iff (f : X ⟶ Y) : IsIso f ↔ Function.Bijective f := by
  rw [Function.Bijective, ← mono_iff, ← epi_iff]
  exact ⟨fun _ => ⟨inferInstance, inferInstance⟩,
    fun ⟨_, _⟩ => isIso_of_mono_of_epi _⟩

end Chains

end

end OAI.CategoryTheory.DG

/-! Tensor exactness and compatibility of `vectors`. -/

namespace OAI.CategoryTheory.DG

noncomputable section

open _root_.CategoryTheory MonoidalCategory OAI.Algebra.BigradedComplex BigradedDG DGCat

open Limits
namespace Chains

variable (X : Cochain)

lemma tensor_vectors_left :
    tensorLeft X ⋙ vectors = vectors ⋙ tensorLeft (vectors.obj X) := rfl

instance : PreservesColimits (tensorLeft X) := by
  have : PreservesColimits (tensorLeft X ⋙ vectors) := by
    rw [tensor_vectors_left]; infer_instance
  exact preservesColimits_of_reflects_of_preserves _ vectors

instance : PreservesFiniteLimits (tensorLeft X) := by
  have : PreservesFiniteLimits (tensorLeft X ⋙ vectors) := by
    rw [tensor_vectors_left]; infer_instance
  exact preservesFiniteLimits_of_reflects_of_preserves _ vectors

open BraidedCategory

instance : PreservesColimits (tensorRight X) :=
  preservesColimits_of_natIso (tensorLeftIsoTensorRight X)

instance : PreservesFiniteLimits (tensorRight X) :=
  preservesFiniteLimits_of_natIso (tensorLeftIsoTensorRight X)

end Chains

end

end OAI.CategoryTheory.DG
