module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Scheme.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ArithBasic

/-!
# Functorial lifting in a model via shears
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles

open P2.H SharedCat
open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.Monoidal

universe u

variable {R G : Type u}
    [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
    [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
    [SmallCategory G] [Abelian G] [Length G]
    [MonoidalCategory G] [SymmetricCategory G] [Linear ℚ G] [TensorExact G]
    [Length.Complete G] [Length.Multiplicative G]
    {D : Decoration R} {F : R ⥤ G} [F.Additive] [F.Braided]
    {s : Scheme D F}

namespace Scheme.Model

variable (m : s.Model)

section Shear

variable {X Y : R} (x : D.Mark X) (y : D.Mark Y)

omit [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R] [Length G]
    [MonoidalCategory G] [SymmetricCategory G] [Linear ℚ G] [TensorExact G] [Length.Complete G]
    [Length.Multiplicative G] [F.Braided] in
private lemma hom_ext {Z : G} {f g : F.obj (X ⊞ Y) ⟶ Z}
    (h : F.map biprod.inl ≫ f = F.map biprod.inl ≫ g)
    (k : F.map biprod.inr ≫ f = F.map biprod.inr ≫ g) :
    f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← F.map_id, ← biprod.total,
    F.map_add, F.map_comp, F.map_comp]
  simp only [Preadditive.add_comp, Category.assoc, h,k]

lemma generic_fst :
    m.arith.η.map ((m.addIso x y).inv ≫ biprod.fst) = F.map biprod.fst := by
  refine hom_ext ?_ ?_
  · rw [← F.map_comp, ← m.generic_inl x y, ← m.arith.η.map_comp]
    simp
    rfl
  · rw [← F.map_comp, ← m.generic_inr x y, ← m.arith.η.map_comp]
    simp

lemma generic_snd :
    m.arith.η.map ((m.addIso x y).inv ≫ biprod.snd) = F.map biprod.snd := by
  refine hom_ext ?_ ?_
  · rw [← F.map_comp, ← m.generic_inl x y, ← m.arith.η.map_comp]
    simp
  · rw [← F.map_comp, ← m.generic_inr x y, ← m.arith.η.map_comp]
    simp
    rfl

/-- A structural shear gives an integral lifting of the entry. -/
lemma lift_of_shear (f : Y ⟶ X)
    (h : D.Structural (D.add x y) (D.add x y) (Biprod.unipotentLower f)) :
    ∃ g : m.obj y ⟶ m.obj x, m.arith.η.map g = F.map f := by
  obtain ⟨e,he⟩ := m.structural h
  refine ⟨(biprod.inr ≫ (m.addIso x y).hom) ≫ e.hom ≫ ((m.addIso x y).inv ≫ biprod.fst), ?_⟩
  rw [m.arith.η.map_comp, m.generic_inr, m.arith.η.map_comp, he, m.generic_fst,
    ← F.map_comp, ← F.map_comp]
  simp [Biprod.unipotentLower]

end Shear
end Scheme.Model

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- Compatible markings along a functor. -/
structure Decoration.Pattern (D : Decoration R) (ι : C ⥤ R) [ι.Braided] where
  mark (X : C) : D.Mark (ι.obj X)
  shear {X Y : C} (f : Y ⟶ X) :
    D.Structural (D.add (mark X) (mark Y)) (D.add (mark X) (mark Y))
      (Biprod.unipotentLower (ι.map f))
  tensor (X Y : C) : D.Structural (D.mul (mark X) (mark Y)) (mark (X ⊗ Y)) (μIso ι X Y)
  unit : D.Structural D.one (mark (𝟙_ C)) (εIso ι)

namespace Scheme.Model

variable (m : s.Model) {ι : C ⥤ R} [ι.Braided] (p : D.Pattern ι)

/-- Integral braided functor on marked objects. -/
@[instance_reducible] def functor : C ⥤ m.arith.C where
  obj X := m.obj (p.mark X)
  map f := (m.lift_of_shear _ _ _ (p.shear f)).choose
  map_id X := generic_map_injective (by
    rw [(m.lift_of_shear _ _ _ (p.shear (𝟙 X))).choose_spec, m.arith.η.map_id, ι.map_id, F.map_id]
    rfl)
  map_comp f g := generic_map_injective (by
    rw [m.arith.η.map_comp, (m.lift_of_shear _ _ _ (p.shear f)).choose_spec,
      (m.lift_of_shear _ _ _ (p.shear g)).choose_spec,
      (m.lift_of_shear _ _ _ (p.shear (f ≫ g))).choose_spec, ι.map_comp, F.map_comp])

lemma generic_map {X Y : C} (f : X ⟶ Y) :
    m.arith.η.map ((m.functor p).map f) = F.map (ι.map f) :=
  (m.lift_of_shear _ _ _ (p.shear f)).choose_spec

instance bundle_functor (X : C) : Bundle ((m.functor p).obj X) :=
  m.bundle_obj _

instance [Preadditive C] [ι.Additive] : (m.functor p).Additive where
  map_add {X Y} f g := generic_map_injective (by
    rw [generic_map, m.arith.η.map_add, generic_map, generic_map, ι.map_add, F.map_add])

lemma lift_of_tensor {X Y Z : R} (x : D.Mark X) (y : D.Mark Y) (z : D.Mark Z)
    {i : X ⊗ Y ≅ Z} (h : D.Structural (D.mul x y) z i) :
    ∃ e : m.obj x ⊗ m.obj y ≅ m.obj z,
      μ m.arith.η _ _ ≫ m.arith.η.map e.hom = μ F X Y ≫ F.map i.hom := by
  obtain ⟨e,he⟩ := m.structural h
  refine ⟨m.mulIso x y ≪≫ e, ?_⟩
  rw [Iso.trans_hom, Functor.map_comp, he, ← Category.assoc, m.generic_mulIso]

private def unitCmp : 𝟙_ _ ≅ (m.functor p).obj (𝟙_ _) :=
  m.oneIso ≪≫ (m.structural p.unit).choose

private def tensorCmp (X Y : C) :
    (m.functor p).obj X ⊗ (m.functor p).obj Y ≅ (m.functor p).obj (X ⊗ Y) :=
  (m.lift_of_tensor _ _ _ (p.tensor X Y)).choose

private lemma generic_map' {X Y : C} (f : X ⟶ Y) :
    m.arith.η.map ((m.functor p).map f) = (ι ⋙ F).map f := m.generic_map p f

private lemma unit_cmp :
    ε m.arith.η ≫ m.arith.η.map (m.unitCmp p).hom = ε (ι ⋙ F) := by
  rw [unitCmp, Iso.trans_hom, Functor.map_comp, (m.structural p.unit).choose_spec,
    ← Category.assoc, generic_oneIso]
  rfl

@[reassoc]
private lemma tensor_cmp (X Y : C) :
    μ m.arith.η _ _ ≫ m.arith.η.map (m.tensorCmp p X Y).hom = μ (ι ⋙ F) X Y :=
  (m.lift_of_tensor _ _ _ (p.tensor X Y)).choose_spec

@[instance_reducible] private def monoidal : (m.functor p).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := m.unitCmp p
  μIso := m.tensorCmp p
  μIso_hom_natural_left {X Y} f X' := by
    apply generic_map_injective
    rw [m.arith.η.map_comp, m.arith.η.map_comp, ← cancel_epi (μ m.arith.η _ _),
      ← μ_natural_left_assoc, tensor_cmp, tensor_cmp_assoc]
    simp only [generic_map']
    exact μ_natural_left (ι ⋙ F) f X'
  μIso_hom_natural_right {X Y} X' f := by
    apply generic_map_injective
    rw [m.arith.η.map_comp, m.arith.η.map_comp, ← cancel_epi (μ m.arith.η _ _),
      ← μ_natural_right_assoc, tensor_cmp, tensor_cmp_assoc]
    simp only [generic_map']
    exact μ_natural_right (ι ⋙ F) X' f
  associativity X Y Z := by
    apply generic_map_injective
    rw [m.arith.η.map_comp, m.arith.η.map_comp, m.arith.η.map_comp, m.arith.η.map_comp,
      ← cancel_epi (μ m.arith.η _ _), ← cancel_epi (μ m.arith.η _ _ ▷ _),
      Functor.LaxMonoidal.associativity_assoc m.arith.η, ← μ_natural_left_assoc,
      ← μ_natural_right_assoc, ← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      tensor_cmp, tensor_cmp_assoc, tensor_cmp, tensor_cmp]
    simp only [generic_map']
    exact Functor.LaxMonoidal.associativity (ι ⋙ F) X Y Z
  left_unitality X := by
    apply generic_map_injective
    rw [m.arith.η.map_comp, m.arith.η.map_comp, ← cancel_epi (μ m.arith.η _ _),
      ← cancel_epi (ε m.arith.η ▷ _),
      ← Functor.LaxMonoidal.left_unitality m.arith.η, ← μ_natural_left_assoc, ← comp_whiskerRight_assoc,
      unit_cmp, tensor_cmp_assoc]
    simp only [generic_map']
    exact Functor.LaxMonoidal.left_unitality (ι ⋙ F) X
  right_unitality X := by
    apply generic_map_injective
    rw [m.arith.η.map_comp, m.arith.η.map_comp, ← cancel_epi (μ m.arith.η _ _),
      ← cancel_epi (_ ◁ ε m.arith.η),
      ← Functor.LaxMonoidal.right_unitality m.arith.η, ← μ_natural_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, unit_cmp, tensor_cmp_assoc]
    simp only [generic_map']
    exact Functor.LaxMonoidal.right_unitality (ι ⋙ F) X
}

@[no_expose] instance : (m.functor p).Braided where
  toMonoidal := m.monoidal p
  braided X Y := by
    change (m.tensorCmp p X Y).hom ≫ _ = _ ≫ (m.tensorCmp p Y X).hom
    apply generic_map_injective
    rw [m.arith.η.map_comp, m.arith.η.map_comp, ← cancel_epi (μ m.arith.η _ _),
      tensor_cmp_assoc, Functor.LaxBraided.braided_assoc, tensor_cmp, generic_map']
    exact Functor.LaxBraided.braided (F := ι ⋙ F) X Y

lemma generic_ε :
    ε m.arith.η ≫ m.arith.η.map (ε (m.functor p)) = ε F ≫ F.map (ε ι) :=
  m.unit_cmp p

lemma generic_μ (X Y : C) :
    μ m.arith.η _ _ ≫ m.arith.η.map (μ (m.functor p) X Y) =
      μ F (ι.obj X) (ι.obj Y) ≫ F.map (μ ι X Y) :=
  m.tensor_cmp p X Y

end Scheme.Model
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles
