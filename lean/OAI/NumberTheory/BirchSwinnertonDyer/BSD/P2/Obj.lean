module
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.Algebra.Category.Grp.AB

/-!
# Universal abelian realization of additive diagrams

To organize checking after arbitrary additive realizations we embed the
additive category into a single abelian category of additive functors on
the tests (additive functors to abelian groups). This embedding is by
projective objects and reflects split monomorphy.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSD.P2

universe h u v k

namespace Additive
section

variable (C D : Type*) [Category* C] [Category* D] [Preadditive C] [Preadditive D]
variable (J : Type*) [Category* J]

instance [HasLimitsOfShape J D] :
    (additiveFunctor C D).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro F ⟨p⟩
    constructor
    intro X Y f g
    apply (isLimitOfPreserves ((evaluation C D).obj Y) p.isLimit).hom_ext
    intro j
    let π : F ⟶ p.diag.obj j := p.π.app j
    have : (p.diag.obj j).Additive := p.prop_diag_obj j
    change F.map (f + g) ≫ π.app Y = (F.map f + F.map g) ≫ π.app Y
    rw [Preadditive.add_comp, π.naturality, π.naturality f, π.naturality g, Functor.map_add,
      Preadditive.comp_add]

instance [HasColimitsOfShape J D] :
    (additiveFunctor C D).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro F ⟨p⟩
    constructor
    intro X Y f g
    apply (isColimitOfPreserves ((evaluation C D).obj X) p.isColimit).hom_ext
    intro j
    let ι : p.diag.obj j ⟶ F := p.ι.app j
    have : (p.diag.obj j).Additive := p.prop_diag_obj j
    change ι.app X ≫ F.map (f + g) = ι.app X ≫ (F.map f + F.map g)
    rw [Preadditive.comp_add, ← ι.naturality, ← ι.naturality f, ← ι.naturality g, Functor.map_add,
      Preadditive.add_comp]


instance (priority := high) [HasFiniteLimits D] :
    HasFiniteLimits (C ⥤+ D) :=
  ⟨fun _ => inferInstance⟩

instance (priority := high) [HasFiniteColimits D] :
    HasFiniteColimits (C ⥤+ D) :=
  ⟨fun _ => inferInstance⟩

instance [HasFiniteLimits D] :
    PreservesFiniteLimits (AdditiveFunctor.forget C D) :=
  ⟨fun _ => inferInstance⟩

instance [HasFiniteColimits D] :
    PreservesFiniteColimits (AdditiveFunctor.forget C D) :=
  ⟨fun _ => inferInstance⟩

instance (priority := high) [HasFilteredColimitsOfSize.{u,v} D] :
    HasFilteredColimitsOfSize.{u,v} (C ⥤+ D) :=
  ⟨fun _ => inferInstance⟩

instance [HasColimitsOfShape J D] [HasExactColimitsOfShape J D] [HasFiniteLimits D] :
    HasExactColimitsOfShape J (C ⥤+ D) := by
  have : ReflectsFiniteLimits (AdditiveFunctor.forget C D) := ⟨fun _ => inferInstance⟩
  exact HasExactColimitsOfShape.domain_of_functor _ (AdditiveFunctor.forget C D)

instance [HasFilteredColimitsOfSize.{u,v} D] [HasFiniteLimits D] [AB5OfSize.{u,v} D] :
    AB5OfSize.{u,v} (C ⥤+ D) := ⟨fun _ => inferInstance⟩

end

instance (priority := low) : AB5OfSize.{0,0} AddCommGrpCat.{h} :=
  AB5OfSize_shrink.{0,0,h,h} _

section

variable (C D : Type*) [Category* C] [Category* D]

/-- Abelian transfer along conservative exact functor. -/
@[instance_reducible]
def abelian [Preadditive C] [Abelian D] [HasFiniteLimits C] [HasFiniteColimits C]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.ReflectsIsomorphisms] : Abelian C := by
  have : ∀ {X Y : C} (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f) := by
    intro X Y f
    have : IsIso (F.map (Abelian.coimageImageComparison f)) := by
      rw [Arrow.isIso_iff_isIso_of_isIso (Abelian.PreservesCoimageImageComparison.iso F f).hom]
      infer_instance
    exact isIso_of_reflects_iso _ F
  exact Abelian.ofCoimageImageComparisonIsIso

instance (priority := high) [Preadditive C] [Abelian D] : Abelian (C ⥤+ D) :=
  abelian _ _ (AdditiveFunctor.forget C D)

end

end Additive

variable (P : Type*) [Category.{h} P] [Preadditive P]

abbrev TestAb := P ⥤+ AddCommGrpCat.{h}
abbrev Obj := TestAb P ⥤+ AddCommGrpCat.{h}

def reps : P ⥤ Obj P :=
  (additiveFunctor _ _).lift (AdditiveFunctor.forget P _).flip fun X =>
    show (AdditiveFunctor.forget P AddCommGrpCat ⋙ (evaluation _ _).obj X).Additive from
      inferInstance

instance : (reps P).Additive where
  map_add {X Y f g} := by
    ext F : 3
    exact F.1.map_add

variable {P}


@[simp] theorem reps_obj_obj_obj (X : P) (F : TestAb P) :
    ((reps P).obj X).obj.obj F = F.obj.obj X := rfl
@[simp] theorem reps_obj_obj_map (X : P) {F G : TestAb P} (f : F ⟶ G) :
    ((reps P).obj X).obj.map f = f.hom.app X := rfl
@[simp] theorem reps_map_hom_app {X Y : P} (f : X ⟶ Y) (F : TestAb P) :
    ((reps P).map f).hom.app F = F.obj.map f := rfl

namespace Obj

def eval (F : TestAb P) : Obj P ⥤ AddCommGrpCat.{h} :=
  AdditiveFunctor.forget _ _ ⋙ (evaluation _ _).obj F

@[simp] theorem eval_obj (F : TestAb P) (X : Obj P) :
    (eval F).obj X = X.obj.obj F := rfl

@[simp] theorem eval_map (F : TestAb P) {X Y : Obj P} (f : X ⟶ Y) :
    (eval F).map f = f.hom.app F := rfl

def repsEval (F : TestAb P) : reps P ⋙ eval F ≅ F.obj := Iso.refl _

instance (F : TestAb P) : (eval F).Additive := by unfold eval; infer_instance

instance (F : TestAb P) (J : Type*) [Category* J]
    [HasLimitsOfShape J AddCommGrpCat.{h}] :
    PreservesLimitsOfShape J (eval F) := by unfold eval; infer_instance

instance (F : TestAb P) (J : Type*) [Category* J]
    [HasColimitsOfShape J AddCommGrpCat.{h}] :
    PreservesColimitsOfShape J (eval F) := by unfold eval; infer_instance

instance (F : TestAb P) : PreservesFiniteLimits (eval F) := ⟨fun _ => inferInstance⟩
instance (F : TestAb P) : PreservesFiniteColimits (eval F) := ⟨fun _ => inferInstance⟩

end Obj

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
