module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Stack
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Basic.Finite.Sum

/-!
# Induction on a stack
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

variable {κ : Type} {E : κ → Type} {I : Type}

namespace Stack

variable [∀ k, Nonempty (E k)]

/-- Split off a block with a coordinate reindexing. -/
lemma uncons [Finite I] (S : Stack E I) (a : S.Slot) :
    ∃ (J : Type) (_ : Finite J) (T : Stack E J) (e : E a.kind ⊕ J ≃ I),
      (∀ i, e (.inl i) = a.emb i) ∧ ((single E a.kind).sum T).reindex e = S := by
  let R := {b : S.Slot // b ≠ a}
  let J := Σ b : R, E b.1.kind
  let T : Stack E J := sigma (fun b => single E b.1.kind)
  let f := Sum.elim a.emb (fun b : J => b.1.1.emb b.2)
  have hb : Function.Bijective f := by
    constructor
    · rintro (x|⟨⟨b,hb⟩,x⟩) (y|⟨⟨c,hc⟩,y⟩) h
      · exact congrArg _ (a.emb.injective h)
      · exact (hc (slot_uniq h.symm)).elim
      · exact (hb (slot_uniq h)).elim
      · change b.emb x = c.emb y at h
        obtain rfl := slot_uniq h
        obtain rfl := b.emb.injective h
        rfl
    · intro i
      obtain ⟨⟨b,x⟩,rfl⟩ := S.coord.surjective i
      by_cases h : b = a
      · subst b; exact ⟨.inl x,rfl⟩
      · exact ⟨.inr ⟨⟨b,h⟩,x⟩,rfl⟩
  let e := Equiv.ofBijective f hb
  refine ⟨J,Finite.of_injective _ (e.injective.comp Sum.inr_injective),T,e,fun _ => rfl,?_⟩
  apply eq_of_subset
  rintro _ ⟨z,hz,rfl⟩
  rcases hz with ⟨_,rfl,rfl⟩|⟨_,⟨b,_,rfl,rfl⟩,rfl⟩
  · exact a.mem
  · exact b.1.mem

theorem build [∀ k, Finite (E k)]
    (P : ∀ (I : Type) [Finite I], Stack E I → Prop)
    (nil : ∀ (I : Type) [Finite I] [IsEmpty I] (S), P I S)
    (one : ∀ k, P _ (single E k))
    (add : ∀ (I J : Type) [Finite I] [Finite J] S T, P I S → P J T → P _ (S.sum T))
    (rename : ∀ (I J : Type) [Finite I] [Finite J] S (e : I ≃ J), P I S → P J (S.reindex e)) :
    ∀ (I : Type) [Finite I] S, P I S := by
  suffices h : ∀ n : ℕ, ∀ (I : Type) [Finite I] S, Nat.card I = n → P I S from
    fun I _ S => h _ I S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro I _ S he
    cases isEmpty_or_nonempty I with
    | inl _ => exact nil I S
    | inr h =>
      let a := (S.coord.symm (Classical.choice h)).1
      obtain ⟨J,hJ,T,e,_,hs⟩ := S.uncons a
      have hj : Nat.card J < n := by
        rw [← he, ← Nat.card_congr e,Nat.card_sum]
        exact Nat.lt_add_of_pos_left Nat.card_pos
      rw [← hs]
      exact rename _ _ _ e (add _ _ _ _ (one _) (ih _ hj J T rfl))

end Stack

end OAI.NumberTheory.Langlands.BlochKato.Cal
