module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin.Keys.Keys
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Concert
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts

/-!
# Effective coordinate lanes

A direct sum on the actualized primary ribbon.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
open _root_.CategoryTheory CategoryTheory P2 P4 Pin SharedCat

open scoped NNReal in
def bank (A : Primary) (p : Nat.Primes) (n : ℕ) : ℝ≥0 :=
  ⟨((n * A.height : ℕ) : ℝ) * Sense.effectCost p,mul_nonneg (Nat.cast_nonneg _) (Sense.effectCost_nonneg p)⟩

def debit (A : Primary) (c : ℝ) (p : Nat.Primes) (n : ℕ) : Ceiling :=
  Finsupp.single (.finite p) (Real.exp c * bank A p n)

variable {C : Context} (b : Cabin C) (a : Spokes) (A : Primary)
variable (c : ℝ) (p : Nat.Primes) (n : ℕ)

abbrev dent := Keys.fee (b.radio p n) A (b.axis a.root) c

abbrev phrase := Keys.word A () c

abbrev ins (j : A.obj.ι) : b.Instrument p n a 1 (phrase A c) 0 :=
  Keys.col (b.radio p n) A (b.axis a.root) c j

abbrev outRow (j : A.obj.ι) : b.Instrument p n a (phrase A c) 1 (b.dent a A c p n) :=
  Keys.row (b.radio p n) A (b.axis a.root) c j

lemma dent_eq :
    b.dent a A c p n = b.price p a (debit A c p n) := by
  have k : Pole.uniform (debit A c p n) = Sense.effectFee p (n * A.height) c := by
    rw [debit,Pole.uniform_single,mul_comm]
    rfl
  change _ = LegTwist.plain (SBase.ofOrd p (b.rise a (debit A c p n)))
  rw [rise_apply,k]
  rfl

lemma silence : 0 ≤ b.price p a 0 := by simp

namespace Covers
variable {b a A c p n} {D : Sheet C}
variable (h : b.Covers D a)
variable (A : Primary) (c : ℝ) (p : Nat.Primes) (n : ℕ)

def chime (j) :=
  h.music (b.silence a p) (b.ins a A c p n j)

def hush (j) :=
  h.music (b.dent_eq a A c p n).le (b.outRow a A c p n j)

lemma chime_fits (j) : (h.chime A c p n j).Fits 1 := by
  rw [← Wide.Fee.shift_zero]; exact h.music_fits _ _

lemma hush_fits (j) :
    (h.hush A c p n j).Fits (Wide.Fee.shift (debit A c p n)) :=
  h.music_fits _ _

lemma sum_hush_chime :
    ∑ j, h.hush A c p n j ≫ h.chime A c p n j = 𝟙 _ := by
  have fee : b.dent a A c p n + 0 ≤ b.price p a (debit A c p n) := by rw [dent_eq]; simp
  unfold chime hush
  simp only [← h.music_comp _ _ fee, ← h.music_sum]
  have doze := add_nonneg (show 0 ≤ b.dent a A c p n from Keys.fee_nonneg ..) (le_refl 0)
  have v : (∑ j, (b.outRow a A c p n j).comp (b.ins a A c p n j)) =
      (Sat.id _).relax doze :=
    Keys.sum_row_col _ _ _ _
  rw [v, h.music_relax (b.silence a p), h.music_id]

lemma chime_hush (j k) :
    h.chime A c p n j ≫ h.hush A c p n k = if k = j then 𝟙 _ else 0 := by
  have fee : 0 + b.dent a A c p n ≤ b.price p a (debit A c p n) := by rw [dent_eq]; simp
  have doze := add_nonneg (le_refl 0) (show 0 ≤ b.dent a A c p n from Keys.fee_nonneg ..)
  have v : (b.ins a A c p n j).comp (b.outRow a A c p n k) =
      if k = j then (Sat.id _).relax doze else 0 :=
    Keys.col_row _ _ _ _ _ _
  rw [chime,hush, ← h.music_comp _ _ fee,v]
  split
  · rw [h.music_relax (b.silence a p), h.music_id]
  · rw [h.music_zero]

@[instance_reducible]
def lanes :
    Parts (fun _ : A.obj.ι => D.music a 1 p n)
      (D.deck a A c p n) where
  ι := h.chime A c p n
  π := h.hush A c p n
  ι_π _ := by rw [chime_hush, ite_eq_left rfl]
  ι_π_ne e := by rw [chime_hush, ite_eq_right (Ne.symm e)]
  sum_id := ⟨Finset.univ, h.sum_hush_chime A c p n⟩

lemma says_chime (j) {v t d k l} (x : Dial v t d k l) :
    (h.tapeD 1 p n x).Says (h.tapeD (phrase A c) p n x)
      (((b.ins a A c p n j).qslot (b.notes p a v t)).app _ _ (add_zero _).le)
      (((h.chime A c p n j).localMap v).app
        ((h.chime_fits A c p n j v).refl k) ((h.chime_fits A c p n j v).refl l)) :=
  (h.broadcasts_music (b.silence a p) (b.ins a A c p n j) v).says_standard x

end Covers
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
