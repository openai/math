module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES

/-!
# Exact sequences and sparse decompositions
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits Preadditive

namespace BSD.SharedCat

variable {C : Type*} [Category* C]

namespace Parts

variable {I : Type*} {A B D : C} {X Y Z : I → C}

section
variable [Preadditive C]
  (p : Parts X A) (q : Parts Y B)
  (f : ∀ i, X i ⟶ Y i) {u : A ⟶ B}

lemma eq_diag_of_ι (h : ∀ i, p.ι i ≫ u = f i ≫ q.ι i) :
    u = p.diag q f :=
  p.ι_ext (by simp [h])

lemma eq_diag_of_π (h : ∀ i, u ≫ q.π i = p.π i ≫ f i) :
    u = p.diag q f :=
  q.π_ext (by simp [h,diag_π])

lemma diag_mono (H : ∀ i, Mono (f i)) : Mono (p.diag q f) where
  right_cancellation := by
    intro _ g h e
    apply p.π_ext
    intro i
    rw [← cancel_mono (f i), assoc, assoc, ← p.diag_π q f, ← assoc, ← assoc, e]

lemma diag_epi (H : ∀ i, Epi (f i)) : Epi (p.diag q f) where
  left_cancellation := by
    intro _ g h e
    apply q.ι_ext
    intro i
    rw [← cancel_epi (f i), ← p.ι_diag_assoc q f, ← p.ι_diag_assoc q f, e]

end

variable [Abelian C] (p : Parts X A) (q : Parts Y B) (r : Parts Z D)
  (f : ∀ i, X i ⟶ Y i) (g : ∀ i, Y i ⟶ Z i)

lemma diag_exactPair (H : ∀ i, ExactPair (f i) (g i)) :
    ExactPair (p.diag q f) (q.diag r g) := by
  have eq : p.diag q f ≫ q.diag r g = 0 := p.ι_ext (fun i ↦ by simp [(H i).zero_assoc])
  refine ⟨eq, (ShortComplex.exact_iff_kernel_ι_comp_cokernel_π_zero _).mpr ?_⟩
  suffices ∀ {T S : C} (u : T ⟶ B) (v : B ⟶ S), u ≫ q.diag r g = 0 →
      p.diag q f ≫ v = 0 → u ≫ v = 0 from
    this (kernel.ι _) (cokernel.π _) (kernel.condition _) (cokernel.condition _)
  intro T S u v hu hv
  rw [← comp_id u, ← q.total_support, comp_sum, sum_comp]
  apply Finset.sum_eq_zero
  intro i _
  rw [← assoc, assoc (u ≫ _)]
  apply (H i).comp_eq_zero
  · rw [assoc, ← q.diag_π r, ← assoc, hu, zero_comp]
  · rw [← p.ι_diag_assoc q, hv, comp_zero]

lemma diag_isSES (H : ∀ i, IsSES (f i) (g i)) :
    IsSES (p.diag q f) (q.diag r g) :=
  ⟨p.diag_exactPair q r f g (fun i ↦ (H i).toExactPair),
    p.diag_mono q f (fun i ↦ (H i).mono), q.diag_epi r g (fun i ↦ (H i).epi)⟩

end Parts


namespace Bichain

section
variable [Preadditive C] [HasFiniteBiproducts C]
  {K L : Bichain C} [K.Lower] [L.Lower]

lemma map_eq_diag (f : K ⟶ L) (n : ℤ) :
    (map f).f n = (K.parts n).diag (L.parts n) (fun i ↦ (f.f i.1.1).f i.1.2) :=
  (K.parts n).eq_diag_of_ι _ _ (fun _ ↦ ι_map ..)

lemma map_add (f g : K ⟶ L) : map (f + g) = map f + map g := by
  ext n
  apply ι_ext
  intro i j h
  simp

@[simp]
lemma map_zero : map (0 : K ⟶ L) = 0 := by
  simpa using map_add (0 : K ⟶ L) 0

end

attribute [local instance] Abelian.hasFiniteBiproducts

variable [Abelian C] {K L M : Bichain C} [K.Lower] [L.Lower] [M.Lower]
  {f : K ⟶ L} {g : L ⟶ M}

lemma mapExactPair (h : ExactPair f g) : ExactPair (map f) (map g) := by
  apply ExactPair.of_f
  intro n
  rw [map_eq_diag, map_eq_diag]
  exact Parts.diag_exactPair _ _ _ _ _ fun i ↦ (h.f i.1.1).f i.1.2

lemma mapSES (h : IsSES f g) : IsSES (map f) (map g) := by
  apply IsSES.of_f
  intro n
  rw [map_eq_diag, map_eq_diag]
  exact Parts.diag_isSES _ _ _ _ _ fun i ↦ (h.f i.1.1).f i.1.2

end Bichain
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
