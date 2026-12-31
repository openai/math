module

public import OAI.NumberTheory.Langlands.AG.ExactAPI

/-!
# Exact pairs and images
-/

public section

open CategoryTheory Limits CategoryTheory.Category

namespace OAI.NumberTheory.Langlands.AG

variable {C : Type*} [Category* C] [Abelian C]
variable {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}

namespace ExactPair

lemma comp_eq_zero (h : ExactPair f g) {A B : C} {a : A ⟶ Y} {b : Y ⟶ B}
    (ha : a ≫ g = 0) (hb : f ≫ b = 0) : a ≫ b = 0 :=
  h.exact.comp_eq_zero ha hb

lemma of_comp_eq_zero (w : f ≫ g = 0)
    (h : ∀ {A B : C} (a : A ⟶ Y) (b : Y ⟶ B),
      a ≫ g = 0 → f ≫ b = 0 → a ≫ b = 0) :
    ExactPair f g :=
  ⟨w, ((ShortComplex.mk f g w).exact_iff_kernel_ι_comp_cokernel_π_zero).mpr
    (h _ _ (kernel.condition g) (cokernel.condition f))⟩

lemma of_lift (w : f ≫ g = 0)
    (h : ∀ {A : C} (a : A ⟶ Y), a ≫ g = 0 → ∃ a', a' ≫ f = a) :
    ExactPair f g := by
  apply of_comp_eq_zero w
  intro A B a b ha hb
  obtain ⟨a', rfl⟩ := h a ha
  rw [assoc, hb, comp_zero]

lemma of_desc (w : f ≫ g = 0)
    (h : ∀ {B : C} (b : Y ⟶ B), f ≫ b = 0 → ∃ b', g ≫ b' = b) :
    ExactPair f g := by
  apply of_comp_eq_zero w
  intro A B a b ha hb
  obtain ⟨b', rfl⟩ := h b hb
  rw [← assoc, ha, zero_comp]

variable {T : C}

lemma pre_epi_iff (e : T ⟶ X) [Epi e] :
    ExactPair (e ≫ f) g ↔ ExactPair f g := by
  constructor
  · intro h
    apply of_comp_eq_zero (by rw [← cancel_epi e, ← assoc, h.zero, comp_zero])
    intro A B a b ha hb
    exact h.comp_eq_zero ha (by rw [assoc, hb, comp_zero])
  · intro h
    apply of_comp_eq_zero (by rw [assoc, h.zero, comp_zero])
    intro A B a b ha hb
    exact h.comp_eq_zero ha (by rw [← cancel_epi e, ← assoc, hb, comp_zero])

lemma post_mono_iff (i : Z ⟶ T) [Mono i] :
    ExactPair f (g ≫ i) ↔ ExactPair f g := by
  constructor
  · intro h
    apply of_comp_eq_zero (by rw [← cancel_mono i, assoc, h.zero, zero_comp])
    intro A B a b ha hb
    exact h.comp_eq_zero (by rw [← assoc, ha, zero_comp]) hb
  · intro h
    apply of_comp_eq_zero (by rw [← assoc, h.zero, zero_comp])
    intro A B a b ha hb
    exact h.comp_eq_zero (by rw [← cancel_mono i, assoc, ha, zero_comp]) hb

lemma image_ι_iff : ExactPair (image.ι f) g ↔ ExactPair f g := by
  rw [← pre_epi_iff (factorThruImage f), image.fac]

lemma factorThruImage_iff : ExactPair f (factorThruImage g) ↔ ExactPair f g := by
  rw [← post_mono_iff (image.ι g), image.fac]

lemma image_right (h : ExactPair f g) [Mono f] : SEPair f (factorThruImage g) :=
  ⟨factorThruImage_iff.mpr h, inferInstance, inferInstance⟩

lemma image_left (h : ExactPair f g) [Epi g] : SEPair (image.ι f) g :=
  ⟨image_ι_iff.mpr h, inferInstance, inferInstance⟩

lemma image_both (h : ExactPair f g) : SEPair (image.ι f) (factorThruImage g) :=
  (image_ι_iff.mpr h).image_right

variable {S : C}

lemma of_isPullback (h : ExactPair f g) [Mono f]
    {a : S ⟶ T} {b : S ⟶ X} {t : T ⟶ Y} (p : IsPullback a b t f) :
    ExactPair a (t ≫ g) := by
  apply of_lift (by rw [← assoc, p.w, assoc, h.zero, comp_zero])
  intro A u hu
  have hz : (u ≫ t) ≫ g = 0 := by rwa [assoc]
  exact ⟨_, p.lift_fst _ _ (h.lift_f _ hz).symm⟩

lemma of_isPushout (h : ExactPair f g) [Epi g]
    {a : T ⟶ S} {b : Z ⟶ S} {t : Y ⟶ T} (p : IsPushout t g a b) :
    ExactPair (f ≫ t) a := by
  apply of_desc (by rw [assoc, p.w, ← assoc, h.zero, zero_comp])
  intro B u hu
  have hz : f ≫ t ≫ u = 0 := by rwa [← assoc]
  exact ⟨_, p.inl_desc _ _ (h.g_desc _ hz).symm⟩

end ExactPair
end OAI.NumberTheory.Langlands.AG
