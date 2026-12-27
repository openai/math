module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Change
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Abelian

import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Zero

/-!
# Exact realization of test-object matrices

For additive `F : A ⥤ P.RAb`, the extension `P.apply F`
is an exact cocontinuous functor `Obj A ⥤ P.RAb`. On represented
objects this computes F itself (`P.applyReps`). It's functorial
(`P.applyMap`), and respects composition before application
(`P.applyChange`, definitionally).

Thus by taking the universal abelian realization (test-object
matrices) for the underlying additive category of projectives,
an actual realization of the projectives into Probe sheaves can
be applied to the entire diagram, e.g. a chart sheaf and all of
its cohomology calculations.

The construction uses equality of universes: A and P.RAb have the
same hom universe.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Opposite
namespace BSD.Probe
open P2
universe u
variable (P : Probe.{u})

private def tests : P.Cᵒᵖ ⥤ TestAb P.RAb :=
  (additiveFunctor _ _).lift
    (P.toSheaf ⋙ sheafToPresheaf P.top AddCommGrpCat.{u}).flip
    (fun U => show (RAb.eval U.unop).Additive from inferInstance)

private def realizePre : Obj P.RAb ⥤ (P.Cᵒᵖ ⥤ AddCommGrpCat.{u}) :=
  AdditiveFunctor.forget _ _ ⋙ (Functor.whiskeringLeft _ _ _).obj (tests P)

private def realizeSh : Obj P.RAb ⥤ Sheaf P.top AddCommGrpCat.{u} :=
  realizePre P ⋙ presheafToSheaf P.top AddCommGrpCat.{u}

private theorem realizePre_reduced (X : Obj P.RAb) :
    (PreAb.ofPresheaf ((realizePre P).obj X)).Reduced := by
  intro U hU
  refine AddCommGrpCat.isZero_iff_subsingleton.mp
    (show IsZero (X.obj.obj ((tests P).obj (op U))) from ?_)
  apply Functor.map_isZero
  rw [IsZero.iff_id_eq_zero]
  ext A : 3
  have h : IsZero ((((tests P).obj (op U)).obj.obj A)) :=
    AddCommGrpCat.isZero_iff_subsingleton.mpr (A.reduced hU)
  exact h.eq_of_src _ _

-- As in OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Limits, reduction is preserved by sheafification.
private theorem realizeSh_reduced (X : Obj P.RAb) :
    (PreAb.ofPresheaf ((realizeSh P).obj X).obj).Reduced := by
  intro U hU
  let F := (realizePre P).obj X
  let f := toSheafify P.top F
  have surj (y : (sheafify P.top F).obj (op U)) : ∃ x, f.app (op U) x = y := by
    obtain ⟨x,hx⟩ := ((mem_top _).mp (Presheaf.imageSieve_mem P.top f y)).now_quiet hU
    exact ⟨x,hx.trans ((sheafify P.top F).map_id_apply _ y)⟩
  exact ⟨fun y z => by
    obtain ⟨a,rfl⟩ := surj y
    obtain ⟨b,rfl⟩ := surj z
    exact congrArg _ ((realizePre_reduced P X hU).allEq a b)⟩

private def realizeCore : Obj P.RAb ⥤ P.RAb where
  obj X := RAb.ofSheaf _ (realizeSh_reduced P X)
  map f := P.toSheafFullyFaithful.preimage ((realizeSh P).map f)
  map_id X := P.toSheaf.map_injective ((realizeSh P).map_id X)
  map_comp _ _ := P.toSheaf.map_injective ((realizeSh P).map_comp _ _)

local instance : PreservesFiniteLimits (realizeCore P) := by
  have : PreservesFiniteLimits (realizeCore P ⋙ P.toSheaf) := by
    change PreservesFiniteLimits (realizeSh P)
    unfold realizeSh realizePre
    infer_instance
  exact preservesFiniteLimits_of_reflects_of_preserves _ P.toSheaf

local instance : PreservesColimitsOfSize.{u,u} (realizeCore P) := by
  have : PreservesColimitsOfSize.{u,u} (realizeCore P ⋙ P.toSheaf) := by
    change PreservesColimitsOfSize.{u,u} (realizeSh P)
    unfold realizeSh realizePre
    exact ⟨by intros; infer_instance⟩
  exact preservesColimits_of_reflects_of_preserves _ P.toSheaf

local instance : (realizeCore P).Additive := Functor.additive_of_preserves_binary_products _

/-- Represented evaluations recover the given sheaf after realization. -/
private def realizeCoreReps : reps P.RAb ⋙ P.realizeCore ≅ 𝟭 _ :=
  (P.toSheafFullyFaithful.whiskeringRight P.RAb).preimageIso
    (Functor.isoWhiskerLeft P.toSheaf (asIso (sheafificationAdjunction _ _).counit))

-- Seal from kernel for replay performance.
private structure EvData where
  f : Obj P.RAb ⥤ P.RAb
  left : PreservesFiniteLimits f
  right : PreservesColimitsOfSize.{u,u} f
  e : reps P.RAb ⋙ f ≅ 𝟭 _

private opaque evData : EvData P :=
  ⟨realizeCore P, inferInstance, inferInstance, realizeCoreReps P⟩

/-- Exact evaluation on the universal matrix category of the actual category.
Realize an object by evaluating it on the family of tests 'probe at U',
then sheafify. -/
public noncomputable def realize : Obj P.RAb ⥤ P.RAb := (evData P).f

public instance : PreservesFiniteLimits (realize P) := (evData P).left

public instance : PreservesColimitsOfSize.{u,u} (realize P) := (evData P).right

public instance : (realize P).Additive := Functor.additive_of_preserves_binary_products _

/-- Represented evaluations recover the given sheaf after realization. -/
public noncomputable def realizeReps : reps P.RAb ⋙ P.realize ≅ 𝟭 _ := (evData P).e

@[expose] public section
variable {A B : Type*} [Category.{u} A] [Category.{u} B] [Preadditive A] [Preadditive B]

section
variable (F : A ⥤ P.RAb) [F.Additive]

/-- Test-object realization in reduced abelian sheaves. -/
def apply : Obj A ⥤ P.RAb := Obj.change F ⋙ P.realize

instance : (P.apply F).Additive := by unfold apply; infer_instance
instance : PreservesFiniteLimits (P.apply F) := by unfold apply; infer_instance
instance : PreservesFiniteColimits (P.apply F) := by unfold apply; infer_instance

universe v w

instance [UnivLE.{v,u}] [UnivLE.{w,u}] : PreservesColimitsOfSize.{v,w} (P.apply F) :=
  preservesColimitsOfSize_of_univLE.{u,u,v,w} (Obj.change F ⋙ P.realize)

/-- Compatibility with representation. -/
def applyReps : reps A ⋙ P.apply F ≅ F := Functor.isoWhiskerLeft F P.realizeReps

end

variable {F G H : A ⥤ P.RAb} [F.Additive] [G.Additive] [H.Additive]

def applyMap (f : F ⟶ G) : P.apply F ⟶ P.apply G :=
  Functor.whiskerRight (Obj.changeNat f) _

@[simp]
lemma applyMap_id : P.applyMap (𝟙 F) = 𝟙 _ := by
  unfold applyMap apply
  rw [Obj.changeNat_id]
  ext X : 2
  exact P.realize.map_id _

lemma applyMap_comp (f : F ⟶ G) (g : G ⟶ H) :
    P.applyMap (f ≫ g) = P.applyMap f ≫ P.applyMap g := by
  unfold applyMap apply
  rw [Obj.changeNat_comp, Functor.whiskerRight_comp]

lemma applyMap_add (f g : F ⟶ G) :
    P.applyMap (f + g) = P.applyMap f + P.applyMap g := by
  unfold applyMap apply
  rw [Obj.changeNat_add]
  ext X : 2
  exact P.realize.map_add

def applyIso (e : F ≅ G) : P.apply F ≅ P.apply G :=
  Functor.isoWhiskerRight (Obj.changeIso e) _

lemma applyIso_hom (e : F ≅ G) : (P.applyIso e).hom = P.applyMap e.hom := rfl
lemma applyIso_inv (e : F ≅ G) : (P.applyIso e).inv = P.applyMap e.inv := rfl

instance applyMap_isIso (f : F ⟶ G) [IsIso f] : IsIso (P.applyMap f) :=
  inferInstanceAs (IsIso (P.applyIso (asIso f)).hom)

variable (A) in
def applyFunctor : (A ⥤+ P.RAb) ⥤ (Obj A ⥤ P.RAb) where
  obj F := P.apply F.obj
  map f := P.applyMap f.hom
  map_id _ := P.applyMap_id
  map_comp _ _ := P.applyMap_comp _ _

instance : (P.applyFunctor A).Additive where map_add := P.applyMap_add _ _

@[reassoc]
lemma applyMap_reps (f : F ⟶ G) (X : A) :
    (P.applyMap f).app ((reps A).obj X) ≫ (P.applyReps G).hom.app X =
      (P.applyReps F).hom.app X ≫ f.app X :=
  P.realizeReps.hom.naturality (f.app X)

section
variable (S T : B ⥤ A) [S.Additive] [T.Additive]

/-- Compatibility in the matrix category parameter. -/
def applyChange (F : A ⥤ P.RAb) [F.Additive] :
    Obj.change S ⋙ P.apply F ≅ P.apply (S ⋙ F) := Iso.refl _

@[reassoc]
lemma applyChange_reps (X : B) :
    (P.applyChange S F).hom.app ((reps B).obj X) ≫
        (P.applyReps (S ⋙ F)).hom.app X =
      (P.apply F).map ((Obj.changeReps S).hom.app X) ≫
        (P.applyReps F).hom.app (S.obj X) :=
  congrArg (fun t => t ≫ _) ((P.apply F).map_id _).symm

@[reassoc]
lemma applyChange_applyMap (f : F ⟶ G) (X : Obj B) :
    (P.applyChange S F).hom.app X ≫ (P.applyMap (Functor.whiskerLeft S f)).app X =
      (P.applyMap f).app ((Obj.change S).obj X) ≫ (P.applyChange S G).hom.app X :=
  (Category.id_comp _).trans (Category.comp_id _).symm

variable {S T}

@[reassoc]
lemma applyChange_changeNat (f : S ⟶ T) (X : Obj B) :
    (P.applyChange S F).hom.app X ≫ (P.applyMap (Functor.whiskerRight f F)).app X =
      (P.apply F).map ((Obj.changeNat f).app X) ≫ (P.applyChange T F).hom.app X :=
  (Category.id_comp _).trans (Category.comp_id _).symm

end

end

end BSD.Probe

end OAI.NumberTheory.BirchSwinnertonDyer
