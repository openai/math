module

public import OAI.NumberTheory.Langlands.Derived.Eff
import OAI.NumberTheory.Langlands.Derived.Cells

/-! Effaceability of all shifts of tot objects, hence of null objects. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Derived

open CategoryTheory Limits
open scoped Ac ZeroObject

variable {A : Ac.{0}} {C : TriCat.{0}}

variable {i : A ⥤ C} {X Y Z : C}

private def Pure (i : A ⥤ C) (X : C) : Prop :=
  ∀ ⦃n⦄, n ≠ 0 → Orth i (C.shift X n)

private def Inj (i : A ⥤ C) (a : X ⟶ Y) : Prop :=
  ∀ (T) (f : i.obj T ⟶ X), f ≫ a = 0 → f = 0

private lemma pure {a : X ⟶ Y} {b : Y ⟶ Z} (x : Pure i X) (y : Pure i Y)
    (t : C.tri a b) (inj : Inj i a) : Pure i Z := by
  intro n hn
  by_cases h : n = -1
  · subst n
    obtain ⟨u, s⟩ := t.rot' (C.shift_neg_one Z)
    obtain ⟨v, r⟩ := s.rot' (C.shift_neg_one Y)
    intro T f
    have e : f ≫ u = 0 := inj _ _ (by rw [Category.assoc, s.comp, comp_zero])
    exact r.lift_zero (y hn T) e
  · exact Orth.ext ((t.ext.shift n).rot (C.susp_shift _ n)) (y hn) (x (by omega))

private lemma lift {a : X ⟶ Y} {b : Y ⟶ Z} (x : Pure i X)
    (t : C.tri a b) (T) (f : i.obj T ⟶ Z) :
    ∃ g, g ≫ b = f :=
  let ⟨_, s⟩ := t.rot (C.shift_one X)
  s.lift (x one_ne_zero T _)

variable [Abel A] [i.Additive]

theorem Complexes.eff (h : Complexes i) {T} (k : C.thick (Tot i) T) :
    ∀ n, Eff i (C.shift T n) := by
  apply k _ h.thick
  rintro T ⟨X, Y, Z, u, p, B, r, q, w, s, t, e, t'⟩
  have hs := shortA_iff.mp s
  have x : Pure i (i.obj X) := fun _ => h.orth X
  have y : Pure i (i.obj Y) := fun _ => h.orth Y
  have z : Pure i (i.obj Z) := fun _ => h.orth Z
  have mono : Inj i (arr i u) := by
    intro U f hf
    obtain ⟨g, rfl⟩ := h.full f
    rw [← arr_seq, ← arr_zero] at hf
    have h0 : g = 0 := hs.monic.cancel.mp (by rw [h.inject hf, Mor.zero_seq])
    rw [h0, arr_zero]
  have mono' : Inj i q := by
    intro U f hf
    obtain ⟨g, rfl⟩ := lift x t U f
    obtain ⟨g, rfl⟩ := h.full g
    rw [Category.assoc, e, ← arr_seq, ← arr_zero] at hf
    obtain ⟨j, rfl, _⟩ := s.kernel g (h.inject hf)
    rw [arr_seq, Category.assoc, t.comp, comp_zero]
  have b := pure x y t mono
  intro n
  by_cases hn : n ≠ 0
  · exact (pure b z t' mono' hn).eff
  rw [not_ne_iff.mp hn, C.shift_zero]
  intro U f
  obtain ⟨g, rfl⟩ := lift b t' U f
  obtain ⟨g, rfl⟩ := h.full g
  obtain ⟨V, u', j, hu, hj⟩ := cover hs.epic g
  refine ⟨V, u', hu, ?_⟩
  rw [← Category.assoc, ← arr_seq, hj, arr_seq, ← e,
    Category.assoc, Category.assoc, t'.comp, comp_zero, comp_zero]

end OAI.NumberTheory.Langlands.Derived
