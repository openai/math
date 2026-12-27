module

public import OAI.NumberTheory.BirchSwinnertonDyer.FMExact
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Binary limits on elements
-/

@[expose] public section

noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.SharedCat.FM

variable {C : Type u} [Category.{v} C] [Abelian C] {X Y Z : C} {W : C}

section Biprod

@[simp] lemma ap_fst_inl (x : El X) :
    ap biprod.fst (ap biprod.inl x : El (X ⊞ Y)) = x := by
  rw [← ap_comp, biprod.inl_fst, ap_id]
@[simp] lemma ap_snd_inl (x : El X) :
    ap biprod.snd (ap biprod.inl x : El (X ⊞ Y)) = 0 := by
  rw [← ap_comp, biprod.inl_snd, ap_zero]
@[simp] lemma ap_fst_inr (y : El Y) :
    ap biprod.fst (ap biprod.inr y : El (X ⊞ Y)) = 0 := by
  rw [← ap_comp, biprod.inr_fst, ap_zero]
@[simp] lemma ap_snd_inr (y : El Y) :
    ap biprod.snd (ap biprod.inr y : El (X ⊞ Y)) = y := by
  rw [← ap_comp, biprod.inr_snd, ap_id]

/-- Element of a biproduct. -/
def biPair (x : El X) (y : El Y) : El (X ⊞ Y) :=
  ap biprod.inl x + ap biprod.inr y

@[simp] lemma ap_fst_biPair (x : El X) (y : El Y) :
    ap biprod.fst (biPair x y) = x := by simp [biPair]

@[simp] lemma ap_snd_biPair (x : El X) (y : El Y) :
    ap biprod.snd (biPair x y) = y := by simp [biPair]

@[simp] lemma biPair_eta (x : El (X ⊞ Y)) :
    biPair (ap biprod.fst x) (ap biprod.snd x) = x := by
  rw [biPair, ← ap_comp, ← ap_comp, ← ap_add, biprod.total, ap_id]

lemma biprod_ext {x y : El (X ⊞ Y)} (h₁ : ap biprod.fst x = ap biprod.fst y)
    (h₂ : ap biprod.snd x = ap biprod.snd y) : x = y := by
  rw [← biPair_eta x, h₁, h₂, biPair_eta]

lemma biPair_surjective (z : El (X ⊞ Y)) : ∃ x y, biPair x y = z :=
  ⟨_, _, biPair_eta z⟩

@[simp] lemma ap_biprod_lift (f : X ⟶ Y) (g : X ⟶ Z) (x : El X) :
    ap (biprod.lift f g) x = biPair (ap f x) (ap g x) := by
  apply biprod_ext
  · rw [← ap_comp, biprod.lift_fst, ap_fst_biPair]
  · rw [← ap_comp, biprod.lift_snd, ap_snd_biPair]

@[simp] lemma ap_biprod_desc (f : X ⟶ Z) (g : Y ⟶ Z) (x : El (X ⊞ Y)) :
    ap (biprod.desc f g) x = ap f (ap biprod.fst x) + ap g (ap biprod.snd x) := by
  obtain ⟨x, y, rfl⟩ := biPair_surjective x
  rw [ap_fst_biPair, ap_snd_biPair, biPair, map_add,
    ← ap_comp, ← ap_comp, biprod.inl_desc, biprod.inr_desc]

lemma ap_biprod_map (f : W ⟶ Y) (g : X ⟶ Z) (x : El (W ⊞ X)) :
    ap (biprod.map f g) x = biPair (ap f (ap biprod.fst x)) (ap g (ap biprod.snd x)) := by
  apply biprod_ext
  · rw [← ap_comp, biprod.map_fst, ap_comp, ap_fst_biPair]
  · rw [← ap_comp, biprod.map_snd, ap_comp, ap_snd_biPair]

@[simp] lemma ap_fst_map (f : W ⟶ Y) (g : X ⟶ Z) (x : El (W ⊞ X)) :
    ap biprod.fst (ap (biprod.map f g) x) = ap f (ap biprod.fst x) := by
  rw [ap_biprod_map, ap_fst_biPair]
@[simp] lemma ap_snd_map (f : W ⟶ Y) (g : X ⟶ Z) (x : El (W ⊞ X)) :
    ap biprod.snd (ap (biprod.map f g) x) = ap g (ap biprod.snd x) := by
  rw [ap_biprod_map, ap_snd_biPair]

@[simp] lemma ap_biprod_map_biPair (f : W ⟶ Y) (g : X ⟶ Z) (w : El W) (x : El X) :
    ap (biprod.map f g) (biPair w x) = biPair (ap f w) (ap g x) := by
  rw [ap_biprod_map, ap_fst_biPair, ap_snd_biPair]

end Biprod

section Pullback

lemma isPullback_iff (t : W ⟶ X) (l : W ⟶ Y) (r : X ⟶ Z) (b : Y ⟶ Z) :
    IsPullback t l r b ↔ t ≫ r = l ≫ b ∧
      (∀ x y, ap t x = ap t y ∧ ap l x = ap l y → x = y) ∧
      (∀ x y, ap r x = ap b y → ∃ w, ap t w = x ∧ ap l w = y) := by
  by_cases hc : t ≫ r = l ≫ b
  · let F := embedding C ⋙ forget _
    rw [← IsPullback.map_iff F hc, Types.isPullback_iff,
      ← F.map_comp, ← F.map_comp]
    simp only [hc]
    rfl
  · exact ⟨fun h => (hc h.w).elim, fun h => (hc h.1).elim⟩

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsPullback.ex_el {t : W ⟶ X} {l : W ⟶ Y}
    {r : X ⟶ Z} {b : Y ⟶ Z} (pb : IsPullback t l r b)
    (x : El X) (y : El Y) (h : ap r x = ap b y) :
    ∃ w, ap t w = x ∧ ap l w = y :=
  ((isPullback_iff ..).mp pb).2.2 _ _ h

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.IsPullback.el_ext {t : W ⟶ X} {l : W ⟶ Y}
    {r : X ⟶ Z} {b : Y ⟶ Z} (pb : IsPullback t l r b)
    {x y : El W} (ht : ap t x = ap t y) (hl : ap l x = ap l y) :
    x = y :=
  ((isPullback_iff ..).mp pb).2.1 _ _ ⟨ht, hl⟩

lemma pullback_ex (r : X ⟶ Z) (b : Y ⟶ Z) (x : El X) (y : El Y)
    (h : ap r x = ap b y) :
    ∃ w, ap (pullback.fst r b) w = x ∧ ap (pullback.snd r b) w = y :=
  (IsPullback.of_hasPullback r b).ex_el x y h

lemma pullback_ext {r : X ⟶ Z} {b : Y ⟶ Z} {x y : El (pullback r b)}
    (ht : ap (pullback.fst r b) x = ap (pullback.fst r b) y)
    (hl : ap (pullback.snd r b) x = ap (pullback.snd r b) y) : x = y :=
  (IsPullback.of_hasPullback r b).el_ext ht hl

lemma ap_pullback_condition {r : X ⟶ Z} {b : Y ⟶ Z} (x : El (pullback r b)) :
    ap r (ap (pullback.fst r b) x) = ap b (ap (pullback.snd r b) x) := by
  rw [← ap_comp, ← ap_comp, pullback.condition]

end Pullback

end BSD.SharedCat.FM

end OAI.NumberTheory.BirchSwinnertonDyer
