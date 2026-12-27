module
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES
public import Mathlib.CategoryTheory.Preadditive.Comma

/-!
# Exactness and additivity of the mapping fiber functor

`isSES_map`: a short exact sequence of arrows in cochain complexes
induces a short exact sequence of mapping fibers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace CategoryTheory
variable {C : Type*} [Category* C] [Abelian C] {X Y Z X' Y' Z' : C}
  {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}

lemma ExactPair.of_comp_eq_zero (h : f ≫ g = 0)
    (h' : ∀ {A B : C} (a : A ⟶ Y) (b : Y ⟶ B),
      a ≫ g = 0 → f ≫ b = 0 → a ≫ b = 0) :
    ExactPair f g :=
  ⟨h, (ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero _).2 <|
    h' _ _ (kernel.condition _) (cokernel.condition _)⟩

lemma ExactPair.biprod_map (h : ExactPair f g) (h' : ExactPair f' g') :
    ExactPair (biprod.map f f') (biprod.map g g') := by
  apply of_comp_eq_zero
  · apply biprod.hom_ext <;> simp [h.zero, h'.zero]
  intro A B a b ha hb
  have h₁ : (a ≫ biprod.fst) ≫ biprod.inl ≫ b = 0 :=
    h.comp_eq_zero
      (by rw [Category.assoc, ← biprod.map_fst g g', ← Category.assoc, ha, zero_comp])
      (by rw [← biprod.inl_map_assoc f f', hb, comp_zero])
  have h₂ : (a ≫ biprod.snd) ≫ biprod.inr ≫ b = 0 :=
    h'.comp_eq_zero
      (by rw [Category.assoc, ← biprod.map_snd g g', ← Category.assoc, ha, zero_comp])
      (by rw [← biprod.inr_map_assoc f f', hb, comp_zero])
  rw [Category.assoc] at h₁ h₂
  rw [← Category.id_comp b, ← biprod.total]
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, h₁, h₂, add_zero]

lemma IsSES.biprod_map (h : IsSES f g) (h' : IsSES f' g') :
    IsSES (biprod.map f f') (biprod.map g g') := by
  have := h.mono
  have := h'.mono
  have := h.epi
  have := h'.epi
  exact ⟨h.toExactPair.biprod_map h'.toExactPair, inferInstance, inferInstance⟩

end CategoryTheory

namespace CochainComplex.mappingFiber
open _root_.CochainComplex

variable {C : Type*} [Category* C]

section
variable [Preadditive C] [HasBinaryBiproducts C]
  {X X' Y Y' : CochainComplex C ℤ}
  (φ : X ⟶ Y) (ψ : X' ⟶ Y') (a : X ⟶ X') (b : Y ⟶ Y') (h : a ≫ ψ = φ ≫ b)

lemma map_add (a' : X ⟶ X') (b' : Y ⟶ Y') (h' : a' ≫ ψ = φ ≫ b') :
    map φ ψ (a + a') (b + b') (by simp [h, h']) =
    map φ ψ a b h + map φ ψ a' b' h' := by
  ext i
  apply hom_ext ψ (i - 1) (by omega) <;> simp

@[simp] lemma map_zero :
    map φ ψ 0 0 (by simp) = 0 := by
  ext i
  apply hom_ext ψ (i - 1) (by omega) <;> simp

lemma map_smul {R : Type*} [Semiring R] [Linear R C] (r : R) :
    map φ ψ (r • a) (r • b) (by simp [h]) = r • map φ ψ a b h := by
  ext i
  apply hom_ext ψ (i - 1) (by omega) <;> simp

instance : (functor C).Additive where
  map_add {_ _ f g} := map_add _ _ _ _ (Arrow.w f) _ _ (Arrow.w g)

instance isIso_map [IsIso a] [IsIso b] : IsIso (map φ ψ a b h) :=
  let x : Arrow.mk φ ⟶ Arrow.mk ψ := Arrow.homMk a b h
  have : IsIso x.left := inferInstanceAs (IsIso a)
  have : IsIso x.right := inferInstanceAs (IsIso b)
  have : IsIso x := Arrow.isIso_of_isIso_left_of_isIso_right _
  inferInstanceAs <| IsIso ((functor C).map x)

@[reassoc]
lemma map_f_iso_hom (i j : ℤ) (hji : j + 1 = i) :
    (map φ ψ a b h).f i ≫ (iso ψ i j hji).hom =
      (iso φ i j hji).hom ≫ biprod.map (a.f i) (b.f j) := by
  apply biprod.hom_ext <;> simp

@[reassoc]
lemma iso_inv_map_f (i j : ℤ) (hji : j + 1 = i) :
    (iso φ i j hji).inv ≫ (map φ ψ a b h).f i =
      biprod.map (a.f i) (b.f j) ≫ (iso ψ i j hji).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← map_f_iso_hom φ ψ a b h]
  simp

lemma map_f_eq (i j : ℤ) (hji : j + 1 = i) :
    (map φ ψ a b h).f i =
      (iso φ i j hji).hom ≫ biprod.map (a.f i) (b.f j) ≫ (iso ψ i j hji).inv := by
  rw [← iso_inv_map_f φ ψ a b h, Iso.hom_inv_id_assoc]

end

variable [Abelian C]
  {X X' X'' Y Y' Y'' : CochainComplex C ℤ}
  {φ : X ⟶ Y} {ψ : X' ⟶ Y'} {χ : X'' ⟶ Y''}
  {a : X ⟶ X'} {b : Y ⟶ Y'} {h : a ≫ ψ = φ ≫ b}
  {a' : X' ⟶ X''} {b' : Y' ⟶ Y''} {h' : a' ≫ χ = ψ ≫ b'}

instance mono_map [Mono a] [Mono b] : Mono (map φ ψ a b h) := by
  apply HomologicalComplex.mono_of_mono_f
  intro i
  rw [map_f_eq φ ψ a b h i (i - 1) (by omega)]
  infer_instance

instance epi_map [Epi a] [Epi b] : Epi (map φ ψ a b h) := by
  apply HomologicalComplex.epi_of_epi_f
  intro i
  rw [map_f_eq φ ψ a b h i (i - 1) (by omega)]
  infer_instance

lemma exactPair_map (ha : ExactPair a a') (hb : ExactPair b b') :
    ExactPair (map φ ψ a b h) (map ψ χ a' b' h') := by
  apply ExactPair.of_f
  intro i
  let j := i - 1
  have hji : j + 1 = i := by dsimp [j]; omega
  exact ((ha.f i).biprod_map (hb.f j)).of_iso (iso φ i j hji).symm
    (iso ψ i j hji).symm (iso χ i j hji).symm
    (iso_inv_map_f φ ψ a b h i j hji) (iso_inv_map_f ψ χ a' b' h' i j hji)

lemma isSES_map (ha : IsSES a a') (hb : IsSES b b') :
    IsSES (map φ ψ a b h) (map ψ χ a' b' h') := by
  have := ha.mono
  have := hb.mono
  have := ha.epi
  have := hb.epi
  exact ⟨exactPair_map ha.toExactPair hb.toExactPair, inferInstance, inferInstance⟩

end CochainComplex.mappingFiber

end OAI.NumberTheory.BirchSwinnertonDyer
