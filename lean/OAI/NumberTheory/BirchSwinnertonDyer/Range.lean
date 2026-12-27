module

public import OAI.NumberTheory.BirchSwinnertonDyer.FullyFaithful

/-!
# Recognizing the image inside the pro-category

Let `F : C ⥤ D` be fully faithful and `X : Pro D`. Then `X` is in the
essential image of `Pro.map F` if and only if every arrow to a constant
factors through a constant from `C`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite

universe v u
variable {C : Type u} [Category.{v} C] {D : Type*} [Category.{v} D]


namespace CategoryTheory.Ind
open _root_.CategoryTheory.Ind

section

variable (X : Ind D)

instance : IsFiltered (CostructuredArrow Ind.yoneda X) := by
  let e := (CostructuredArrow.post Ind.yoneda (Ind.inclusion D) X).asEquivalence.trans
    (CostructuredArrow.mapNatIso yonedaCompInclusion)
  exact IsFiltered.of_final (X.presentation.toCostructuredArrow ⋙ e.inverse)

/-- The canonical cocone on an ind-object. -/
@[expose]
def canonicalCocone : Cocone (CostructuredArrow.proj Ind.yoneda X ⋙ Ind.yoneda) where
  pt := X
  ι := {
    app := fun i => i.hom
    naturality := fun _ _ f => (CostructuredArrow.w f).trans (Category.comp_id _).symm }

/-- The canonical cocone is a colimit. -/
def canonicalIsColimit : IsColimit X.canonicalCocone := by
  have aux (s : Cocone (CostructuredArrow.proj Ind.yoneda X ⋙ Ind.yoneda)) :
      ∃ g : X ⟶ s.pt, ∀ i, i.hom ≫ g = s.ι.app i := by
    obtain ⟨g, h⟩ := exists_obj_desc (𝟭 (Ind D)) (X := X)
      (fun A a => s.ι.app (.mk a))
      (fun f b => s.w (show CostructuredArrow.mk (Ind.yoneda.map f ≫ b) ⟶
        CostructuredArrow.mk b from CostructuredArrow.homMk f rfl))
    exact ⟨g, fun i => h i.left i.hom⟩
  choose g h using aux
  exact {
    desc := g
    fac := h
    uniq := fun s m w => obj_hom_ext (𝟭 (Ind D)) fun A a =>
      (w (.mk a)).trans (h s (.mk a)).symm }

end

section

variable (H : Ind C ⥤ Ind D) [PreservesFilteredColimits H] [H.Full] [H.Faithful]
    (c : C → D) (e : ∀ A, H.obj (Ind.yoneda.obj A) ≅ Ind.yoneda.obj (c A))

include e

theorem essImage_iff_factors (X : Ind D) :
    H.essImage X ↔ ∀ {A} (f : Ind.yoneda.obj A ⟶ X),
      ∃ (B : C) (i : Ind.yoneda.obj A ⟶ Ind.yoneda.obj (c B))
        (r : Ind.yoneda.obj (c B) ⟶ X), i ≫ r = f := by
  constructor
  · rintro ⟨Y, ⟨d⟩⟩ A f
    obtain ⟨j, g, h⟩ := stage (isColimitOfPreserves H Y.presentationIsColimit) (f ≫ d.inv)
    let B := Y.presentation.F.obj j
    change Ind.yoneda.obj A ⟶ H.obj (Ind.yoneda.obj B) at g
    change g ≫ H.map (Y.presentationι j) = f ≫ d.inv at h
    exact ⟨B, g ≫ (e B).hom, (e B).inv ≫ H.map (Y.presentationι j) ≫ d.hom, by
      rw [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, h, Category.assoc,
        d.inv_hom_id, Category.comp_id]⟩
  · intro h
    choose B i r w using (fun j => h (X.presentationι j))
    let ι := inducedFunctor (fun j => CostructuredArrow.mk (r j))
    have s (A) : ∃ j, Nonempty (A ⟶ ι.obj j) := by
      obtain ⟨j, g, t⟩ := stage X.presentationIsColimit A.hom
      change Ind.yoneda.obj A.left ⟶ Ind.yoneda.obj (X.presentation.F.obj j) at g
      obtain ⟨u, hu⟩ := Ind.yoneda.map_surjective (g ≫ i j)
      refine ⟨j, ⟨CostructuredArrow.homMk u ?_⟩⟩
      change Ind.yoneda.map u ≫ r j = A.hom
      rw [hu, Category.assoc, w]
      exact t
    have := IsFiltered.of_exists_of_isFiltered_of_fullyFaithful ι s
    have := Functor.final_of_exists_of_isFiltered_of_fullyFaithful ι s
    exact H.essImage.prop_of_isColimit
      ((Functor.Final.isColimitWhiskerEquiv ι _).symm X.canonicalIsColimit)
      (fun j => ⟨_, ⟨e (B j)⟩⟩)

end

theorem essImage_map_iff (F : C ⥤ D) [F.Full] [F.Faithful] (X : Ind D) :
    (Ind.map F).essImage X ↔ ∀ {A} (f : Ind.yoneda.obj A ⟶ X),
      ∃ (B : C) (i : Ind.yoneda.obj A ⟶ Ind.yoneda.obj (F.obj B))
        (r : Ind.yoneda.obj (F.obj B) ⟶ X), i ≫ r = f :=
  essImage_iff_factors _ _ (mapConstIso F) X

end CategoryTheory.Ind

namespace BSD.SharedCat.Pro

theorem essImage_map_iff (F : C ⥤ D) [F.Full] [F.Faithful] (X : Pro D) :
    (Pro.map F).essImage X ↔ ∀ {A} (f : X ⟶ Pro.const.obj A),
      ∃ (B : C) (i : X ⟶ Pro.const.obj (F.obj B))
        (r : Pro.const.obj (F.obj B) ⟶ Pro.const.obj A), i ≫ r = f := by
  have : PreservesFilteredColimits (Pro.map F).unop :=
    ⟨fun _ => preservesColimitsOfShape_unop _ _⟩
  have : (Pro.map F).unop.Full :=
    ⟨fun {A B} f => by
      obtain ⟨g, w⟩ := (Pro.map F).map_surjective (X := op B) (Y := op A) f.op
      exact ⟨g.unop, congrArg Quiver.Hom.unop w⟩⟩
  have : (Pro.map F).unop.Faithful :=
    ⟨fun h => Quiver.Hom.op_inj ((Pro.map F).map_injective (congrArg Quiver.Hom.op h))⟩
  have e := Ind.essImage_iff_factors (Pro.map F).unop F.op.obj
    (fun A => (mapConstIso F A.unop).symm.unop) X.unop
  constructor
  · rintro ⟨Y, ⟨d⟩⟩ A f
    obtain ⟨B, i, r, w⟩ := e.mp ⟨Y.unop, ⟨d.symm.unop⟩⟩ (A := op A) f.unop
    exact ⟨B.unop, r.op, i.op, congrArg Quiver.Hom.op w⟩
  · intro h
    have : (Pro.map F).unop.essImage X.unop := e.mpr (by
      intro A f
      obtain ⟨B, i, r, w⟩ := h (A := A.unop) f.op
      exact ⟨op B, r.unop, i.unop, congrArg Quiver.Hom.unop w⟩)
    obtain ⟨Y, ⟨d⟩⟩ := this
    exact ⟨op Y, ⟨d.symm.op⟩⟩

end BSD.SharedCat.Pro

end OAI.NumberTheory.BirchSwinnertonDyer
