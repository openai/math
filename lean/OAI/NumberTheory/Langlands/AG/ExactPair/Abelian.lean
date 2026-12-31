module

public import OAI.NumberTheory.Langlands.AG.ExactAPI

/-!
# Exact pairs in abelian categories
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open CategoryTheory.Category

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma ExactPair.of_kernel_condition (h : f ≫ g = 0)
    (e : kernel.ι g ≫ cokernel.π f = 0) : ExactPair f g :=
  ⟨h, (ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero _).mpr e⟩

lemma ExactPair.of_contract (h : f ≫ g = 0) (s : Y ⟶ X) (t : Z ⟶ Y)
    (c : g ≫ t + s ≫ f = 𝟙 Y) : ExactPair f g := by
  apply of_kernel_condition h
  rw [← id_comp (cokernel.π f), ← c, Preadditive.add_comp, assoc, assoc,
    cokernel.condition, comp_zero, add_zero, kernel.condition_assoc, zero_comp]

lemma ExactPair.map_left_exact (h : ExactPair f g) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteLimits F] (m : Mono f) :
    ExactPair (F.map f) (F.map g) :=
  ExactPair.of (h.exact.map_of_mono_of_preservesKernel F m inferInstance)

lemma ExactPair.map_right_exact (h : ExactPair f g) (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesFiniteColimits F] (e : Epi g) :
    ExactPair (F.map f) (F.map g) :=
  ExactPair.of (h.exact.map_of_epi_of_preservesCokernel F e inferInstance)

lemma ExactPair.exists_desc_iso
    {X' Y' Z' : C} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (h : ExactPair f g) (h' : ExactPair f' g') (e : Epi g) (e' : Epi g')
    (a : X ≅ X') (b : Y ≅ Y') (w : f ≫ b.hom = a.hom ≫ f') :
    ∃ c : Z ≅ Z', g ≫ c.hom = b.hom ≫ g' := by
  have z : f ≫ b.hom ≫ g' = 0 := by rw [← assoc, w, assoc, h'.zero, comp_zero]
  have z' : f' ≫ b.inv ≫ g = 0 := by
    rw [← cancel_epi a.hom, ← assoc, ← w, assoc, b.hom_inv_id_assoc, h.zero, comp_zero]
  refine ⟨{
    hom := h.desc _ z
    inv := h'.desc _ z'
    hom_inv_id := by
      rw [← cancel_epi g, g_desc_assoc, assoc, g_desc, b.hom_inv_id_assoc, comp_id]
    inv_hom_id := by
      rw [← cancel_epi g', g_desc_assoc, assoc, g_desc, b.inv_hom_id_assoc, comp_id]
  }, h.g_desc _ z⟩

end OAI.NumberTheory.Langlands.AG
