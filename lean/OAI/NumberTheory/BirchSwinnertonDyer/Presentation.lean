module

public import OAI.NumberTheory.BirchSwinnertonDyer.IndExact
public import Mathlib.CategoryTheory.Limits.EssentiallySmall

/-!
# Presentations over essentially small categories
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite

universe w v u

namespace BSD.SharedCat

section

variable (J : Type*) [Category* J] [EssentiallySmall.{w} J]
    (C : Type*) [Category* C]

theorem hasFilteredColimitsOfShape_small [IsFiltered J]
    [HasFilteredColimitsOfSize.{w, w} C] : HasColimitsOfShape J C :=
  have := IsFiltered.of_equivalence (equivSmallModel.{w} J)
  hasColimitsOfShape_of_equivalence (equivSmallModel.{w} J).symm

theorem hasCofilteredLimitsOfShape_small [IsCofiltered J]
    [HasCofilteredLimitsOfSize.{w, w} C] : HasLimitsOfShape J C :=
  have := IsCofiltered.of_equivalence (equivSmallModel.{w} J)
  hasLimitsOfShape_of_equivalence (equivSmallModel.{w} J).symm

theorem hasExactFilteredColimitsOfShape_small [IsFiltered J]
    [HasFilteredColimitsOfSize.{w, w} C] [AB5OfSize.{w, w} C] [HasColimitsOfShape J C] :
    HasExactColimitsOfShape J C :=
  have := IsFiltered.of_equivalence (equivSmallModel.{w} J)
  HasExactColimitsOfShape.of_domain_equivalence _ (equivSmallModel.{w} J).symm

theorem hasExactCofilteredLimitsOfShape_small [IsCofiltered J]
    [HasCofilteredLimitsOfSize.{w, w} C] [AB5StarOfSize.{w, w} C] [HasLimitsOfShape J C] :
    HasExactLimitsOfShape J C :=
  have := IsCofiltered.of_equivalence (equivSmallModel.{w} J)
  HasExactLimitsOfShape.of_domain_equivalence _ (equivSmallModel.{w} J).symm

variable {C} {D : Type*} [Category* D] (F : C ⥤ D)

theorem preservesFilteredColimitsOfShape_small [IsFiltered J]
    [PreservesFilteredColimitsOfSize.{w, w} F] :
    PreservesColimitsOfShape J F :=
  have := IsFiltered.of_equivalence (equivSmallModel.{w} J)
  preservesColimitsOfShape_of_equiv (equivSmallModel.{w} J).symm F

theorem preservesCofilteredLimitsOfShape_small [IsCofiltered J]
    [PreservesCofilteredLimitsOfSize.{w, w} F] :
    PreservesLimitsOfShape J F :=
  have := IsCofiltered.of_equivalence (equivSmallModel.{w} J)
  preservesLimitsOfShape_of_equiv (equivSmallModel.{w} J).symm F

end

variable {C : Type u} [Category.{v} C] (J : Type*) [Category* J] [EssentiallySmall.{v} J]

instance (priority := low) [HasFiniteColimits C] : HasColimitsOfShape J (Ind C) :=
  hasColimitsOfShape_of_essentiallySmall.{v} _ _

instance (priority := low) [HasFiniteLimits C] : HasLimitsOfShape J (Pro C) :=
  hasLimitsOfShape_of_essentiallySmall.{v} _ _

instance (priority := low) [IsFiltered J] : HasColimitsOfShape J (Ind C) :=
  hasFilteredColimitsOfShape_small.{v} _ _

instance (priority := low) [IsCofiltered J] : HasLimitsOfShape J (Pro C) :=
  hasCofilteredLimitsOfShape_small.{v} _ _

instance (priority := low) [IsFiltered J] [HasFiniteLimits C] :
    HasExactColimitsOfShape J (Ind C) :=
  hasExactFilteredColimitsOfShape_small.{v} _ _

instance (priority := low) [IsCofiltered J] [HasFiniteColimits C] :
    HasExactLimitsOfShape J (Pro C) :=
  hasExactCofilteredLimitsOfShape_small.{v} _ _

instance (priority := low) [IsFiltered J]
    {D : Type*} [Category* D] [HasFilteredColimitsOfSize.{v, v} D] (F : C ⥤ D) :
    PreservesColimitsOfShape J (Ind.extension F) :=
  preservesFilteredColimitsOfShape_small.{v} _ _

instance (priority := low) [IsCofiltered J]
    {D : Type*} [Category* D] [HasCofilteredLimitsOfSize.{v, v} D] (F : C ⥤ D) :
    PreservesLimitsOfShape J (Pro.extension F) :=
  preservesCofilteredLimitsOfShape_small.{v} _ _

instance (priority := low) [IsFiltered J] {D : Type*} [Category.{v} D] (F : C ⥤ D) :
    PreservesColimitsOfShape J (Ind.map F) :=
  preservesFilteredColimitsOfShape_small.{v} _ _

instance (priority := low) [IsCofiltered J] {D : Type*} [Category.{v} D] (F : C ⥤ D) :
    PreservesLimitsOfShape J (Pro.map F) :=
  preservesCofilteredLimitsOfShape_small.{v} _ _

end BSD.SharedCat

namespace CategoryTheory.Ind
open _root_.CategoryTheory.Ind

section

variable {C : Type u} [Category.{v} C]
    {I : Type*} [Category* I] [EssentiallySmall.{v} I] [IsFiltered I]

instance (A : C) :
    PreservesColimitsOfShape I (coyoneda.obj (op (Ind.yoneda.obj A))) :=
  BSD.SharedCat.preservesFilteredColimitsOfShape_small.{v} _ _

variable {F : I ⥤ Ind C} {c : Cocone F}

theorem stage (h : IsColimit c) {A : C} (f : Ind.yoneda.obj A ⟶ c.pt) :
    ∃ i, ∃ g : Ind.yoneda.obj A ⟶ F.obj i, g ≫ c.ι.app i = f :=
  Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (coyoneda.obj (op (Ind.yoneda.obj A))) h) f

theorem stage_eq_iff (h : IsColimit c) {A : C} {i j : I}
    (f : Ind.yoneda.obj A ⟶ F.obj i) (g : Ind.yoneda.obj A ⟶ F.obj j) :
    f ≫ c.ι.app i = g ≫ c.ι.app j ↔
      ∃ k, ∃ a : i ⟶ k, ∃ b : j ⟶ k, f ≫ F.map a = g ≫ F.map b :=
  Types.FilteredColimit.isColimit_eq_iff _
    (isColimitOfPreserves (coyoneda.obj (op (Ind.yoneda.obj A))) h)

theorem stage_eq_iff' (h : IsColimit c) {A : C} {i : I}
    (f g : Ind.yoneda.obj A ⟶ F.obj i) :
    f ≫ c.ι.app i = g ≫ c.ι.app i ↔
      ∃ k, ∃ a : i ⟶ k, f ≫ F.map a = g ≫ F.map a :=
  Types.FilteredColimit.isColimit_eq_iff'
    (isColimitOfPreserves (coyoneda.obj (op (Ind.yoneda.obj A))) h) f g

variable [Abelian C]

theorem stage_zero_iff (h : IsColimit c) {A : C} {i : I}
    (f : Ind.yoneda.obj A ⟶ F.obj i) :
    f ≫ c.ι.app i = 0 ↔ ∃ k, ∃ a : i ⟶ k, f ≫ F.map a = 0 := by
  simpa using stage_eq_iff' h f 0

end

end CategoryTheory.Ind

namespace BSD.SharedCat.Pro

variable {C : Type u} [Category.{v} C]

section

variable {I : Type*} [Category* I] [EssentiallySmall.{v} I] [IsCofiltered I]
    {F : I ⥤ Pro C} {c : Cone F}

theorem stage (h : IsLimit c) {A : C} (f : c.pt ⟶ Pro.const.obj A) :
    ∃ i, ∃ g : F.obj i ⟶ Pro.const.obj A, c.π.app i ≫ g = f := by
  obtain ⟨i, g, w⟩ := Ind.stage (A := op A) (isColimitCoconeLeftOpOfCone F h) f.unop
  exact ⟨i.unop, g.op, congrArg Quiver.Hom.op w⟩

theorem stage_eq_iff (h : IsLimit c) {A : C} {i j : I}
    (f : F.obj i ⟶ Pro.const.obj A) (g : F.obj j ⟶ Pro.const.obj A) :
    c.π.app i ≫ f = c.π.app j ≫ g ↔
      ∃ k, ∃ a : k ⟶ i, ∃ b : k ⟶ j, F.map a ≫ f = F.map b ≫ g := by
  have e := Ind.stage_eq_iff (A := op A) (i := op i) (j := op j)
    (isColimitCoconeLeftOpOfCone F h) f.unop g.unop
  constructor
  · intro w
    obtain ⟨k, a, b, h⟩ := e.mp (congrArg Quiver.Hom.unop w)
    exact ⟨k.unop, a.unop, b.unop, congrArg Quiver.Hom.op h⟩
  · rintro ⟨k, a, b, h⟩
    exact congrArg Quiver.Hom.op (e.mpr ⟨op k, a.op, b.op, congrArg Quiver.Hom.unop h⟩)

theorem stage_eq_iff' (h : IsLimit c) {A : C} {i : I}
    (f g : F.obj i ⟶ Pro.const.obj A) :
    c.π.app i ≫ f = c.π.app i ≫ g ↔
      ∃ k, ∃ a : k ⟶ i, F.map a ≫ f = F.map a ≫ g := by
  have e := Ind.stage_eq_iff' (A := op A) (i := op i)
    (isColimitCoconeLeftOpOfCone F h) f.unop g.unop
  constructor
  · intro w
    obtain ⟨k, a, h⟩ := e.mp (congrArg Quiver.Hom.unop w)
    exact ⟨k.unop, a.unop, congrArg Quiver.Hom.op h⟩
  · rintro ⟨k, a, h⟩
    exact congrArg Quiver.Hom.op (e.mpr ⟨op k, a.op, congrArg Quiver.Hom.unop h⟩)

variable [Abelian C]

theorem stage_zero_iff (h : IsLimit c) {A : C} {i : I}
    (f : F.obj i ⟶ Pro.const.obj A) :
    c.π.app i ≫ f = 0 ↔ ∃ k, ∃ a : k ⟶ i, F.map a ≫ f = 0 := by
  simpa using stage_eq_iff' h f 0

end

section

variable (X : Pro C)

/-- Index category of a chosen presentation. -/
abbrev presentationI := X.unop.presentation.Iᵒᵖ

/-- A chosen presentation diagram. -/
@[expose]
def presentationF : presentationI X ⥤ C := X.unop.presentation.F.leftOp

/-- A chosen presentation cone. -/
@[expose]
def presentationCone : Cone (presentationF X ⋙ Pro.const) := X.unop.presentationCocone.op

/-- Projection of the chosen presentation. -/
@[expose]
def presentationπ (i : presentationI X) :
    X ⟶ Pro.const.obj ((presentationF X).obj i) :=
  (presentationCone X).π.app i

@[reassoc]
theorem presentation_w {i j : presentationI X} (f : i ⟶ j) :
    presentationπ X i ≫ Pro.const.map ((presentationF X).map f) = presentationπ X j :=
  (presentationCone X).w f

/-- The chosen presentation is a limit. -/
def presentationIsLimit : IsLimit (presentationCone X) :=
  X.unop.presentationIsColimit.op

end

end BSD.SharedCat.Pro

end OAI.NumberTheory.BirchSwinnertonDyer
