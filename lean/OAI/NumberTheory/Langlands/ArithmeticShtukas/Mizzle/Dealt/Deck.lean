module
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Dealer's cut

A test object as direct sum of pieces; used in representing steps over
a mask as sums over the positive parts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open CategoryTheory Limits

variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]
  {ι : Type*} [Fintype ι]

/-- The object is a direct sum. -/
def Dealt (x : C) (f : ι → C) : Prop :=
  ∃ p : ∀ i, x ⟶ f i, ∃ j : ∀ i, f i ⟶ x,
    (∀ i, j i ≫ p i = 𝟙 _) ∧
    (∀ i k, i ≠ k → j i ≫ p k = 0) ∧
    ∑ i, p i ≫ j i = 𝟙 _

namespace Dealt

variable {x : C} {f : ι → C} (F : C ⥤ D) [F.Additive]

lemma map (h : Dealt x f) : Dealt (F.obj x) (fun i => F.obj (f i)) := by
  obtain ⟨p,j,d,o,s⟩ := h
  refine ⟨fun i => F.map (p i), fun i => F.map (j i), ?_, ?_, ?_⟩
  · intro i; rw [← F.map_comp, d, F.map_id]
  · intro i k e; rw [← F.map_comp, o _ _ e, F.map_zero]
  · simp_rw [← F.map_comp, ← F.map_sum, s, F.map_id]


/-- Reflect along full and faithful on a range. -/
lemma reflect {P : C → Prop} (hx : P x) (hf : ∀ i, P (f i))
    (b : ∀ u v, P u → P v → Function.Bijective (F.map (X := u) (Y := v)))
    (h : Dealt (F.obj x) (fun i => F.obj (f i))) : Dealt x f := by
  obtain ⟨p,j,d,o,s⟩ := h
  choose q w using fun i => (b _ _ hx (hf i)).2 (p i)
  choose k e using fun i => (b _ _ (hf i) hx).2 (j i)
  refine ⟨q,k, ?_, ?_, (b _ _ hx hx).1 ?_⟩
  · intro i
    apply (b _ _ (hf i) (hf i)).1
    rw [F.map_comp, w, e, d, F.map_id]
  · intro i l z
    apply (b _ _ (hf i) (hf l)).1
    rw [F.map_comp, w, e, o _ _ z, F.map_zero]
  · rw [F.map_sum]
    simp_rw [F.map_comp, w, e]
    rw [s, F.map_id]

lemma iso {y : C} {g : ι → C} (a : x ≅ y) (e : ∀ i, f i ≅ g i)
    (h : Dealt x f) : Dealt y g := by
  obtain ⟨p,j,d,o,s⟩ := h
  refine ⟨fun i => a.inv ≫ p i ≫ (e i).hom, fun i => (e i).inv ≫ j i ≫ a.hom, ?_, ?_, ?_⟩
  · intro i; simp [reassoc_of% d]
  · intro i k l; simp [reassoc_of% (o _ _ l)]
  · simp only [Category.assoc,Iso.hom_inv_id_assoc,← Preadditive.comp_sum]
    simp only [← Category.assoc, ← Preadditive.sum_comp, s, Category.comp_id, Iso.inv_hom_id]

end Dealt
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
