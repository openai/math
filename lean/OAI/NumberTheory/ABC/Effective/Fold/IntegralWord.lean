module

public import OAI.NumberTheory.ABC.Effective.Fold.Padding
import OAI.NumberTheory.ABC.Effective.Fold.SmallMasks
import OAI.NumberTheory.ABC.Transport.BoxWord
import OAI.NumberTheory.ABC.Transport.BoxBoundary

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport
open scoped Pointwise
open Real (exp)
open OAI.LinearAlgebra
open BoxAux

/-- Alphabet of elementary moves used in the repair. -/
@[expose] public def alphabet (s ℓ : ℕ) (W : ℝ) : Set (G s ℤ) :=
  {g | ∃ (i : Fin s) (t : ℤ), |(t : ℝ)| ≤ exp W ∧ (ℓ : ℤ) ∣ t ∧ g = simple i t}

variable {s ℓ : ℕ} {W : ℝ}

/-- A single transvection, with letter magnitudes no bigger than its parameter. -/
private lemma elem_signed [NeZero s] (r : Root s) (d : ℤ) :
    r.elem d ∈ letters s d.natAbs ^ (8 ^ s : ℕ) := by
  rcases eq_or_ne d 0 with rfl | hd
  · rw [Root.elem_zero]
    exact Set.one_mem_pow (one_letters ..)
  have h := elem_cost (Int.natAbs_pos.mpr hd) s r r.step_le d.natAbs
    (Nat.le_self_pow r.step_pos.ne' _)
  rw [Int.natCast_natAbs] at h
  rcases abs_choice d with he | he
  · rwa [he] at h
  · rw [he, Root.elem_neg] at h
    simpa only [inv_inv] using inv_letters_pow h

private lemma scale_elem (c : ℤ) (r : Root s) (t : ℤ) :
    Unitriangular.scale c (r.elem t) = r.elem (c ^ r.step * t) := by
  apply entry_ext
  intro w
  change c ^ w.step * Decoder.entry (r.elem t) w = _
  rw [Root.entry_elem, Root.entry_elem]
  split
  · subst w; rfl
  · exact mul_zero _

/-- Writing out a dilated word for a single transvection. -/
private lemma elem_dvd [NeZero s] (r : Root s) {z : ℤ}
    (hz : |(z : ℝ)| ≤ exp W) (hd : (ℓ : ℤ) ^ r.step ∣ z) :
    r.elem z ∈ alphabet s ℓ W ^ (8 ^ s : ℕ) := by
  obtain ⟨d, rfl⟩ := hd
  have h : Unitriangular.scale (ℓ : ℤ) '' letters s d.natAbs ⊆ alphabet s ℓ W := by
    rintro _ ⟨_, ⟨i, t, ht, rfl⟩, rfl⟩
    refine ⟨i, ℓ * t, le_trans ?_ hz, dvd_mul_right .., ?_⟩
    · simp only [← Int.cast_abs, ← Nat.cast_natAbs, Nat.cast_le,
        Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      exact Nat.mul_le_mul (Nat.le_self_pow r.step_pos.ne' _) ht
    · simp [simple, scale_elem]
  apply Set.pow_subset_pow_left h
  rw [← scale_elem, ← Set.image_pow]
  exact Set.mem_image_of_mem _ (elem_signed ..)

variable {x : G s ℤ}

private lemma word_of_dvd [NeZero s] (hx : Tiny W x)
    (hd : ∀ r : Root s, (ℓ : ℤ) ^ r.step ∣ Decoder.entry x r) :
    x ∈ alphabet s ℓ W ^ wordLength s := by
  have ho : 1 ∈ alphabet s ℓ W :=
    ⟨0, 0, by simpa using (Real.exp_pos W).le, dvd_zero _, (simple_zero _).symm⟩
  rw [wordLength, mul_comm, pow_mul]
  apply Set.pow_subset_pow_right (Set.one_mem_pow ho) (Box.root_card_aux s)
  exact mem_pow_card_root _ x (fun r => elem_dvd r (hx _ _) (hd r))

/-- A small mask trivial modulo ℓ^s is a short word, trivial letterwise modulo ℓ. -/
public lemma Tiny.word [NeZero s] (hx : Tiny W x) (h : reduceHom s ℓ x = 1) :
    x ∈ alphabet s ℓ W ^ wordLength s := by
  refine word_of_dvd hx fun r => dvd_trans (pow_dvd_pow _ r.step_le) ?_
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change Decoder.entry (reduceHom s ℓ x) r = _
  rw [h, entry_one]

/-- Inverse entry bound by accumulating letter costs. -/
private lemma inv_word (hW : 0 ≤ W) {n : ℕ} (hx : x ∈ alphabet s ℓ W ^ n) :
    Tiny (n * (s + W)) x⁻¹ := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, Set.mem_one] at hx
    rw [hx, inv_one, Nat.cast_zero, zero_mul]
    exact Tiny.of_entry le_rfl (by simp)
  | succ n ih =>
    rw [pow_succ] at hx
    obtain ⟨z, hz, _, ⟨i, t, ht, _, rfl⟩, rfl⟩ := hx
    rw [mul_inv_rev, ← simple_neg, Nat.cast_succ, add_mul, one_mul, add_comm (_ * _)]
    exact (Tiny.simple i hW (by rwa [Int.cast_neg, abs_neg])).mul (ih hz)

/-- Coarse inverse entry bound. -/
public lemma Tiny.inv [NeZero s] (hx : Tiny W x) (hW : 0 ≤ W) :
    Tiny (wordLength s * (s + W)) x⁻¹ :=
  inv_word hW (word_of_dvd (ℓ := 1) hx (by simp))

end OAI.NumberTheory.ABC.Effective.Fold
