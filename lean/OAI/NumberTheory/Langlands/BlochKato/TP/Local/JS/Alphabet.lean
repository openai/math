module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS.Pair
import OAI.NumberTheory.Langlands.Tilt.TiltClosed
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Finite fields of tilt constants
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

variable {p f : ℕ} [Fact p.Prime]

structure Alphabet (p f : ℕ) [Fact p.Prime] where
  F : Type
  [field : Field F]
  [finite : Fintype F]
  [characteristic : CharP F p]
  card : Fintype.card F = p^f
  big : 4 ≤ p^f
  emb : F →+* TiltO p
  covers (c : TiltO p) : c ^ p^f = c → ∃ x, emb x = c

attribute [instance] Alphabet.field Alphabet.finite Alphabet.characteristic

namespace Alphabet

variable (L : Alphabet p f)

lemma four : 4 ≤ Fintype.card L.F := L.big.trans_eq L.card.symm

lemma fixed (a : L.F) : (L.emb a) ^ p^f = L.emb a := by
  rw [← map_pow, ← L.card, FiniteField.pow_card]

open Polynomial

local notation "C" => Tilt p (Cp p)

lemma exists_alphabet (hq : 4 ≤ p^f) : Nonempty (Alphabet p f) := by
  have q : 1 < p^f := by omega
  have hf : f ≠ 0 := by rintro rfl; simp at q
  let F := (iterateFrobenius C p f).eqLocusField (.id _)
  have mem (x) : x ∈ F ↔ x ^ p^f = x := by
    rw [RingHom.mem_eqLocusField, iterateFrobenius_def]
    rfl
  let P : Polynomial C := X ^ p^f - X
  let e : F ≃ P.rootSet C := Equiv.subtypeEquiv (Equiv.refl _) fun x => by
    rw [mem_rootSet_of_ne (FiniteField.X_pow_card_sub_X_ne_zero _ q),
      mem, map_sub, aeval_X_pow, aeval_X, sub_eq_zero]
    rfl
  let : Fintype F := Fintype.ofEquiv _ e.symm
  have card : Fintype.card F = p^f := calc
    _ = _ := Fintype.card_congr e
    _ = P.natDegree := card_rootSet_eq_natDegree
      (galois_poly_separable _ _ (dvd_pow_self p hf)) (IsAlgClosed.splits _)
    _ = _ := FiniteField.X_pow_card_sub_X_natDegree_eq _ q
  have unit (x : F) : (x : C) ∈ unitBall C := by
    change ‖(x : C)‖ ≤ 1
    by_contra! h
    have lt := pow_right_strictMono₀ h q
    dsimp only at lt
    rw [pow_one, ← norm_pow, (mem _).mp x.property] at lt
    exact lt.false
  refine ⟨{
    F := F
    card := card
    big := hq
    emb := RingHom.codRestrict F.subtype _ unit
    covers := ?_ }⟩
  intro c hc
  exact ⟨⟨c.val, (mem _).mpr (congrArg Subtype.val hc)⟩, Subtype.ext rfl⟩

end Alphabet
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS
