module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Protocol
import Mathlib.Data.Sigma.Order
import Mathlib.Data.Sum.Order

/-!
# Packaging bits in protocol tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Classical Finset

universe u

namespace BSD.P2.Protocol

abbrev Bits (n : ℕ) := Fin n → Bool

@[simp] lemma card_bits (n : ℕ) : Fintype.card (Bits n) = 2^n := by
  simp [Bits]

variable {I O : Type}

abbrev Msg (n : I → ℕ) := ∀ i, Bits (n i)

lemma card_msg [Fintype I] [DecidableEq I] (n : I → ℕ) :
    Fintype.card (Msg n) = 2^(∑ i, n i) := by
  simp [Msg, Fintype.card_pi, Finset.prod_pow_eq_pow_sum]

structure Block {X : I → Type} (G Y : O → Setoid (∀ i, X i)) where
  N : ℕ
  d : ℕ
  n : I → ℕ
  m : O → ℕ
  start : Msg n → Bits d
  sample : Msg n → Fin N → ∀ i, X i
  enc : Msg n → Msg m
  sample_iff (a b : Msg n) (i : I) : start a = start b →
    ((∀ j, sample a j i = sample b j i) ↔ a i = b i)
  enc_iff (a b : Msg n) (o : O) :
    (∀ j, (G o).r (sample a j) (sample b j)) →
    (enc a o = enc b o ↔ ∀ j, (Y o).r (sample a j) (sample b j))

variable {S : Type u} [Fintype I] [Fintype O] [LinearOrder O]
  {w : Finset S → ℝ}

lemma bundle (hw : BitIneq w) (A : I → Finset S) (B : O → Finset S)
    (n : I → ℕ) (m : O → ℕ) (d : ℕ)
    (start : Msg n → Bits d) (y : Msg n → Msg m)
    (recov : ∀ x z, start x = start z → y x = y z → x = z)
    (predict : ∀ o s, s ∈ B o → ∀ x z,
      start x = start z → (∀ i, s ∈ A i → x i = z i) →
      (∀ j < o, y x j = y z j) → y x o = y z o) :
    ∑ i, w (A i) * n i ≤ w ∅ * d + ∑ o, w (B o) * m o := by
  let a (j : Σ i, Fin (n i)) := A j.1
  let b : Fin d ⊕ (Σ o, Fin (m o)) → Finset S := Sum.elim (fun _ => ∅) (fun j => B j.1)
  let addr (x : (Σ i, Fin (n i)) → Bool) : Msg n := fun i k => x ⟨i,k⟩
  let ord : LinearOrder (Fin d ⊕ (Σ o, Fin (m o))) :=
    inferInstanceAs (LinearOrder (Lex (Fin d ⊕ Lex (Σ o, Fin (m o)))))
  suffices hb : @BitCode _ _ _ ord.toLT a b by
    simpa [a, b, Fintype.sum_sum_type, Fintype.sum_sigma, mul_comm]
      using @hw _ _ _ _ ord a b hb
  refine ⟨fun x => Sum.elim (start (addr x)) (fun j => y (addr x) j.1 j.2), ?_, ?_⟩
  · intro x z e
    have hz : addr x = addr z := recov _ _
      (funext fun k => congrFun e (.inl k))
      (funext fun o => funext fun k => congrFun e (.inr ⟨o,k⟩))
    funext j
    exact congrFun (congrFun hz j.1) j.2
  · rintro (_|⟨o,k⟩) s hs x z hi hy
    · exact (notMem_empty _ hs).elim
    refine congrFun (predict o s hs (addr x) (addr z) ?_ ?_ ?_) k
    · funext l
      exact hy (.inl l) (Sum.Lex.inl_lt_inr l
        (toLex (⟨o,k⟩ : Σ o, Fin (m o))))
    · exact fun i h => funext fun l => hi ⟨i,l⟩ h
    · intro j hj
      funext l
      have e : toLex (⟨j,l⟩ : Σ o, Fin (m o)) < toLex ⟨o,k⟩ :=
        Sigma.Lex.left _ _ hj
      have e' := (Sum.Lex.inr_lt_inr_iff (α := Fin d)).mpr e
      exact hy (.inr ⟨j,l⟩) e'

lemma encodeBits (α : Type) (k : ℕ) :
    ∃ enc : Finset α → α → Bits k, ∀ s : Finset α,
      s.card ≤ 2^k → ∀ a ∈ s, ∀ b ∈ s, enc s a = enc s b → a = b := by
  have (s : Finset α) : ∃ e : α → Bits k,
      s.card ≤ 2^k → ∀ a ∈ s, ∀ b ∈ s, e a = e b → a = b := by
    by_cases h : s.card ≤ 2^k
    · obtain ⟨e⟩ : Nonempty (s ↪ Bits k) :=
        Function.Embedding.nonempty_of_card_le (by simpa)
      refine ⟨fun a => if ha : a ∈ s then e ⟨a,ha⟩ else default, ?_⟩
      intro _ a ha b hb
      dsimp only
      rw [_root_.dite_eq_left ha, _root_.dite_eq_left hb]
      exact fun h => congrArg Subtype.val (e.injective h)
    · exact ⟨default, fun h' => (h h').elim⟩
  choose e he using this
  exact ⟨e,he⟩

end BSD.P2.Protocol

end OAI.NumberTheory.BirchSwinnertonDyer
