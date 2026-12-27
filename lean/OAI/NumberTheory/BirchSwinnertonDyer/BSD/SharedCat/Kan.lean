module

public import OAI.NumberTheory.BirchSwinnertonDyer.Presentation


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open _root_.CategoryTheory CategoryTheory Limits Preadditive Functor

section

variable {B D A : Type*} [Category* B] [Category* D] [Category* A]
    [Preadditive B] [Preadditive D] [Preadditive A] [HasBinaryBiproducts B]

variable (i : B ⥤ D) [i.Additive] (F : B ⥤ A) [F.Additive]

theorem additive_pointwise_left_extension (H : D ⥤ A) (η : F ⟶ i ⋙ H)
    (h : (LeftExtension.mk H η).IsPointwiseLeftKanExtension) : H.Additive := by
  let k {X Y} (a : i.obj X ⟶ Y) : F.obj X ⟶ H.obj Y :=
    η.app X ≫ H.map a
  have w {X X' Y} (f : X ⟶ X') (a : i.obj X' ⟶ Y) :
      F.map f ≫ k a = k (i.map f ≫ a) := by
    dsimp only [k]
    erw [η.naturality_assoc, H.map_comp]
    rfl
  have add {X Y} (a b : i.obj X ⟶ Y) : k (a + b) = k a + k b := by
    let c : i.obj (X ⊞ X) ⟶ Y := (i.map biprod.fst ≫ a) + (i.map biprod.snd ≫ b)
    have ca : i.map biprod.inl ≫ c = a := by
      simp [c, comp_add, ← Functor.map_comp_assoc]
    have cb : i.map biprod.inr ≫ c = b := by
      simp [c, comp_add, ← Functor.map_comp_assoc]
    rw [← ca, ← cb, ← add_comp, ← Functor.map_add, ← w, Functor.map_add, add_comp, w, w]
  have post {X Y Z} (a : i.obj X ⟶ Y) (f : Y ⟶ Z) : k a ≫ H.map f = k (a ≫ f) := by
    simp [k]
  constructor
  intro Y Z f g
  refine IsColimit.hom_ext (h Y) fun a => ?_
  change k a.hom ≫ H.map (f + g) = k a.hom ≫ (H.map f + H.map g)
  rw [comp_add, post, post, post, comp_add, add]

end

universe v

/-- Extend an additive realization from an essentially small full additive
subcategory to a larger category, at the cost of replacing the target
by its ind-category. -/
theorem extend_additive
    {B D A : Type*} [Category* B] [Category* D] [Category.{v} A]
    [Preadditive B] [Preadditive D] [Abelian A] [HasBinaryBiproducts B]
    [EssentiallySmall.{v} B] [LocallySmall.{v} D]
    (i : B ⥤ D) [i.Full] [i.Faithful] [i.Additive] (F : B ⥤ A) [F.Additive] :
    ∃ H : D ⥤ Ind A, H.Additive ∧ Nonempty (F ⋙ Ind.yoneda ≅ i ⋙ H) := by
  have : i.HasPointwiseLeftKanExtension (F ⋙ Ind.yoneda) := by intro; infer_instance
  have h := i.isPointwiseLeftKanExtensionLeftKanExtensionUnit (F ⋙ Ind.yoneda)
  have : IsIso (i.leftKanExtensionUnit (F ⋙ Ind.yoneda)) := h.isIso_hom
  exact ⟨_, additive_pointwise_left_extension i _ _ _ h,
    ⟨asIso (i.leftKanExtensionUnit (F ⋙ Ind.yoneda))⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
