module

public import OAI.NumberTheory.BirchSwinnertonDyer.Presentation

/-!
# Lifting full faithfulness to Ind and Pro
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite

universe v u

namespace CategoryTheory.Ind
open _root_.CategoryTheory.Ind

variable {C : Type u} [Category.{v} C] {D : Type*} [Category.{v} D]

section

variable (H : Ind C ⥤ Ind D) [PreservesFilteredColimits H]
    [(Ind.yoneda ⋙ H).Faithful]
    (c : ∀ A, Ind.yoneda.essImage (H.obj (Ind.yoneda.obj A)))

include c

set_option backward.isDefEq.respectTransparency false in
private theorem injective_from_constant {A : C} {X : Ind C} (f g : Ind.yoneda.obj A ⟶ X)
    (h : H.map f = H.map g) : f = g := by
  obtain ⟨B, ⟨e⟩⟩ := c A
  obtain ⟨i, f, rfl⟩ := stage X.presentationIsColimit f
  obtain ⟨j, g, rfl⟩ := stage X.presentationIsColimit g
  rw [Functor.map_comp, Functor.map_comp] at h
  obtain ⟨k, a, b, w⟩ := (stage_eq_iff (i := i) (j := j)
    (isColimitOfPreserves H X.presentationIsColimit)
    (e.hom ≫ H.map f) (e.hom ≫ H.map g)).mp (by
      rw [Category.assoc, Category.assoc]
      exact congrArg (e.hom ≫ ·) h)
  rw [Category.assoc, Category.assoc, cancel_epi,
      Functor.comp_map _ H, Functor.comp_map _ H,
      ← H.map_comp, ← H.map_comp] at w
  have aux {C' : C} (u v : Ind.yoneda.obj A ⟶ Ind.yoneda.obj C')
      (h : H.map u = H.map v) : u = v := by
    obtain ⟨u, rfl⟩ := Ind.yoneda.map_surjective u
    obtain ⟨v, rfl⟩ := Ind.yoneda.map_surjective v
    rw [(Ind.yoneda ⋙ H).map_injective h]
  exact (stage_eq_iff X.presentationIsColimit f g).mpr ⟨k, a, b, aux _ _ w⟩

theorem faithful_of_constants : H.Faithful where
  map_injective {X _} f g h := X.presentationIsColimit.hom_ext fun _ =>
    injective_from_constant H c _ _ (by erw [H.map_comp _ f, H.map_comp _ g, h])

variable [(Ind.yoneda ⋙ H).Full]

set_option backward.isDefEq.respectTransparency false in
omit [(Ind.yoneda ⋙ H).Faithful] in
private theorem surjective_from_constant {A : C} {X : Ind C}
    (f : H.obj (Ind.yoneda.obj A) ⟶ H.obj X) :
    ∃ g, H.map g = f := by
  obtain ⟨B, ⟨e⟩⟩ := c A
  obtain ⟨i, u, h⟩ :=
    stage (isColimitOfPreserves H X.presentationIsColimit) (e.hom ≫ f)
  obtain ⟨v, w⟩ := (Ind.yoneda ⋙ H).map_surjective
    (Y := X.presentation.F.obj i) (e.inv ≫ u)
  change _ ≫ H.map (X.presentationι i) = _ at h
  refine ⟨Ind.yoneda.map v ≫ X.presentationι i, ?_⟩
  rw [Functor.comp_map] at w
  rw [H.map_comp, w, Category.assoc, h, e.inv_hom_id_assoc]

theorem full_of_constants : H.Full where
  map_surjective {X Y} f := by
    have := faithful_of_constants H c
    choose a ha using fun (A) (b : Ind.yoneda.obj A ⟶ X) =>
      surjective_from_constant H c (H.map b ≫ f)
    have w {A B : C} (u : A ⟶ B) (b : Ind.yoneda.obj B ⟶ X) :
        Ind.yoneda.map u ≫ a B b = a A (Ind.yoneda.map u ≫ b) := H.map_injective (by
      rw [H.map_comp, ha, ha, H.map_comp, Category.assoc])
    obtain ⟨g, h⟩ := exists_obj_desc (𝟭 (Ind C)) a w
    change ∀ A b, b ≫ g = a A b at h
    exact ⟨g, obj_hom_ext H fun A b => by erw [← H.map_comp, h, ha]⟩

end

variable (F : C ⥤ D)

instance [F.Faithful] : (Ind.map F).Faithful :=
  have := Functor.Faithful.of_iso (yonedaCompMapIso F).symm
  faithful_of_constants _ (fun A => ⟨_, ⟨(mapConstIso F A).symm⟩⟩)

instance [F.Faithful] [F.Full] : (Ind.map F).Full :=
  have := Functor.Faithful.of_iso (yonedaCompMapIso F).symm
  have := Functor.Full.of_iso (yonedaCompMapIso F).symm
  full_of_constants _ (fun A => ⟨_, ⟨(mapConstIso F A).symm⟩⟩)

end CategoryTheory.Ind

namespace BSD.SharedCat.Pro

variable {C : Type u} [Category.{v} C] {D : Type*} [Category.{v} D]

section

variable (H : Pro C ⥤ Pro D) [PreservesCofilteredLimits H]
    [(Pro.const ⋙ H).Faithful]
    (c : ∀ A, Pro.const.essImage (H.obj (Pro.const.obj A)))

local instance : PreservesFilteredColimits H.unop :=
  ⟨fun _ => preservesColimitsOfShape_unop _ _⟩

local instance : (Ind.yoneda ⋙ H.unop).Faithful :=
  inferInstanceAs (Pro.const ⋙ H).leftOp.Faithful

include c

omit [PreservesCofilteredLimits H] [(Pro.const ⋙ H).Faithful] in
private theorem constants_unop (A : Cᵒᵖ) :
    Ind.yoneda.essImage (H.unop.obj (Ind.yoneda.obj A)) := by
  obtain ⟨B, ⟨e⟩⟩ := c A.unop
  exact ⟨op B, ⟨e.symm.unop⟩⟩

theorem faithful_of_constants : H.Faithful :=
  have := Ind.faithful_of_constants H.unop (constants_unop H c)
  inferInstanceAs H.unop.op.Faithful

theorem full_of_constants [(Pro.const ⋙ H).Full] : H.Full :=
  have : (Ind.yoneda ⋙ H.unop).Full := inferInstanceAs (Pro.const ⋙ H).leftOp.Full
  have := Ind.full_of_constants H.unop (constants_unop H c)
  inferInstanceAs H.unop.op.Full

end

variable (F : C ⥤ D)

instance [F.Faithful] : (Pro.map F).Faithful :=
  have := Functor.Faithful.of_iso (constCompMapIso F).symm
  faithful_of_constants _ (fun A => ⟨_, ⟨(mapConstIso F A).symm⟩⟩)

instance [F.Faithful] [F.Full] : (Pro.map F).Full :=
  have := Functor.Faithful.of_iso (constCompMapIso F).symm
  have := Functor.Full.of_iso (constCompMapIso F).symm
  full_of_constants _ (fun A => ⟨_, ⟨(mapConstIso F A).symm⟩⟩)

end BSD.SharedCat.Pro

end OAI.NumberTheory.BirchSwinnertonDyer
