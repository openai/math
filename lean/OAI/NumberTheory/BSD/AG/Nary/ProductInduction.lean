module
public import OAI.NumberTheory.BSD.AG.Nary.Product
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Induction for relative products
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG
namespace IsPi

variable {A : Type} [CommRing A] {P Q : Space} [Over A P] [Over A Q]

private theorem oo {X Y Z : Space} [Over A X] [Over A Y] [Over A Z]
    {f : Hom X Y} {g : Hom Y Z} (hg : g.IsOver A) (hf : f.IsOver A) :
    (g.comp f).IsOver A :=
  fun _ => (congrArg f.reg (hg _)).trans (hf _)

variable {I : Type} {X : I → Space} [∀ i, Over A (X i)] {p : ∀ i, Hom P (X i)}

theorem empty [IsEmpty I] (e : IsPi A p) : (base A P).IsIso := by
  obtain ⟨f, ⟨hf,-⟩, -⟩ := e.lifts (T := Spec A) (fun i => isEmptyElim i) (fun i => isEmptyElim i)
  have hb : (base A P).IsOver A := fun _ => rfl
  exact ⟨f, e.hom_ext (oo hf hb) (fun _ => rfl) (fun i => isEmptyElim i),
    (isOver_iff ..).mp hf⟩

theorem split (e : IsPi A p) (i : I)
    {q : ∀ j : {j // j ≠ i}, Hom Q (X j)} (e' : IsPi A q) :
    ∃ r : Hom P Q, IsProd A (p i) r ∧ ∀ j, (q j).comp r = p j := by
  classical
  obtain ⟨r, ⟨hr, hh⟩, -⟩ := e'.lifts _ (fun j => e.over j)
  refine ⟨r, ⟨e.over _, hr, ?_⟩, hh⟩
  intro T _ u v hu hv
  let w (j : I) : Hom T (X j) :=
    if h : j = i then h ▸ u else (q ⟨j,h⟩).comp v
  have wi : w i = u := by simp [w]
  have wj (j) : w j.val = (q j).comp v := by simp [w, j.prop]
  have hw (j) : (w j).IsOver A := by
    by_cases h : j = i
    · rwa [h, wi]
    · rw [wj ⟨j,h⟩]
      exact oo (e'.over _) hv
  obtain ⟨f, ⟨hf, he⟩, hf'⟩ := e.lifts w hw
  refine ⟨f, ⟨hf, (he i).trans wi, e'.hom_ext (oo hr hf) hv ?_⟩, ?_⟩
  · intro j
    rw [← Hom.comp_assoc, hh, he, wj]
  · rintro g ⟨hg, hi, hj⟩
    refine hf' g ⟨hg, fun j => ?_⟩
    by_cases h : j = i
    · rw [h, hi, wi]
    · rw [wj ⟨j,h⟩, ← hj, ← Hom.comp_assoc, hh]

theorem card_tail_lt [Finite I] (i : I) : Nat.card {j // j ≠ i} < Nat.card I := by
  classical
  let := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_lt (x := i) (not_not_intro rfl)

theorem property [Finite I] (e : IsPi A p) (D : (T : Space) → [Over A T] → Prop)
    (h₀ : ∀ {T : Space} [Over A T], (base A T).IsIso → D T)
    (h₂ : ∀ {T U V : Space} [Over A T] [Over A U] [Over A V] {u : Hom T U} {v : Hom T V},
      IsProd A u v → D U → D V → D T)
    (h : ∀ i, D (X i)) : D P := by
  induction hn : Nat.card I using Nat.strong_induction_on generalizing P I with
  | h n ih =>
    cases isEmpty_or_nonempty I with
    | inl hem => exact h₀ e.empty
    | inr hne =>
      obtain ⟨i⟩ := hne
      have tail := RelPi.isPi A (fun j : {j // j ≠ i} => X j)
      obtain ⟨r, hr, -⟩ := e.split i tail
      exact h₂ hr (h i) (ih _ ((card_tail_lt i).trans_eq hn) tail (fun j => h j) rfl)

end IsPi
end OAI.NumberTheory.BSD.AG
