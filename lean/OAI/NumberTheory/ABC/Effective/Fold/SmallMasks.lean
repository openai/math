module

public import OAI.NumberTheory.ABC.Effective.Fold.Padding
import OAI.NumberTheory.ABC.Effective.Bounds
import OAI.NumberTheory.ABC.Transport.BoxBoundary
import OAI.NumberTheory.ABC.Decoder.Group

/-!
# Tiny masks for folding

* Basic facts on reduction of masks.
* Integer residue mod ℓ^s ≤ exp X²
* Bounds on hub-scale boxes and reduced masks.

The notations here help keep the folding construction separate from
the proof of the bridge.
-/

public section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport
open Real (exp log)
open OAI.LinearAlgebra

variable {s : ℕ} {x y : G s ℤ} {W V : ℝ}

@[simp] lemma reduceHom_simple (ℓ : ℕ) (i : Fin s) (z : ℤ) :
    reduceHom s ℓ (simple i z) = simple i (z : ZMod (ℓ ^ s)) :=
  map_simple ..

@[simp] lemma reduceHom_central [NeZero s] (ℓ : ℕ) (z : ℤ) :
    reduceHom s ℓ (central s z) = central s (z : ZMod (ℓ ^ s)) :=
  map_central ..

@[simp] lemma reduceHom_reduce (ℓ : ℕ) (x : G s ℤ) :
    reduceHom s ℓ (reduce ℓ x) = reduceHom s ℓ x := by
  apply entry_ext
  intro r
  change ((Decoder.entry (reduce ℓ x) r : ℤ) : ZMod (ℓ ^ s)) = _
  rw [reduce, entry_ofEntry, ZMod.intCast_mod]
  rfl

lemma Tiny.mono (hx : Tiny V x) (h : V ≤ W) : Tiny W x :=
  fun i j => (hx i j).trans (Real.exp_le_exp.mpr h)

lemma Tiny.mul (hx : Tiny V x) (hy : Tiny W y) : Tiny (s + V + W) (x * y) := by
  change BoxAux.Bound (Unitriangular.map (Int.castRingHom ℝ) (x * y)).toMatrix (s + V + W)
  rw [map_mul, Unitriangular.toMatrix_mul]
  apply BoxAux.Bound.mul hx hy

lemma Tiny.of_entry (hW : 0 ≤ W) (h : ∀ r, |((Decoder.entry x r : ℤ) : ℝ)| ≤ exp W) :
    Tiny W x := by
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact h ⟨i, j, hij⟩
  · rw [x.diag_one, Int.cast_one, abs_one]
    exact Real.one_le_exp hW
  · rw [x.below_diag_zero hij, Int.cast_zero, abs_zero]
    exact (Real.exp_pos _).le

lemma Tiny.elem (r : Root s) {z : ℤ} (hW : 0 ≤ W) (h : |(z : ℝ)| ≤ exp W) :
    Tiny W (r.elem z) := by
  apply Tiny.of_entry hW
  intro q
  rw [Root.entry_elem]
  split
  · exact h
  · simpa only [Int.cast_zero, abs_zero] using (Real.exp_pos W).le

lemma Tiny.simple (i : Fin s) {z : ℤ} (hW : 0 ≤ W) (h : |(z : ℝ)| ≤ exp W) :
    Tiny W (simple i z) :=
  Tiny.elem _ hW h

lemma Tiny.central [NeZero s] {z : ℤ} (hW : 0 ≤ W) (h : |(z : ℝ)| ≤ exp W) :
    Tiny W (central s z) :=
  Tiny.elem _ hW h

end OAI.NumberTheory.ABC.Effective.Fold

namespace OAI.NumberTheory.ABC.Effective.Params
open ABC Decoder Transport Fold Real

variable (p : Params)

lemma modulus_small (ℓ : p.primes) :
    ((ℓ.val ^ p.s : ℕ) : ℝ) ≤ exp (p.X ^ 2) := by
  rw [Nat.cast_pow]
  calc
    _ ≤ (p.H ^ 100) ^ p.s := pow_le_pow_left₀ (by positivity) (p.prime_hi ℓ) _
    _ ≤ exp (p.X ^ 2) := by
      rw [← log_le_iff_le_exp (by have := p.H_pos; positivity),
        log_pow, log_pow, ← mul_assoc, mul_comm _ (↑(100 : ℕ) : ℝ), sq p.X]
      have : (↑(100 : ℕ) : ℝ) * p.s ≤ p.X := by
        calc
          _ ≤ (p.s : ℝ) ^ 2 := by
            rw [sq]
            exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) p.s_lo) (Nat.cast_nonneg _)
          _ ≤ p.k := (pow_le_pow_right₀ p.one_le_s (by decide)).trans p.s_pow
          _ ≤ p.X := p.k_le_X
      exact mul_le_mul_of_nonneg_left p.log_H (by positivity) |>.trans
        (mul_le_mul_of_nonneg_right this p.X_pos.le)

lemma tiny_box {A : ℝ} (hA : A ≤ (p.s : ℝ) ^ 220) (x : Box p.s A) : Tiny p.X x.val := by
  apply Tiny.of_entry p.X_pos.le
  intro r
  rw [Box.entry_val, Int.cast_natCast, abs_of_nonneg (by positivity)]
  refine (x.coord_lt r).le.trans (exp_le_exp.mpr ?_)
  calc
    _ ≤ r.step * (p.s : ℝ) ^ 220 := by gcongr
    _ ≤ (p.s : ℝ) ^ 221 := by rw [pow_succ' _ 220]; gcongr; exact r.step_le
    _ ≤ p.X := (pow_le_pow_right₀ p.one_le_s (by decide)).trans (p.s_pow.trans p.k_le_X)

lemma small_mod (ℓ : p.primes) (z : ℤ) :
    |((z % (ℓ.val ^ p.s : ℕ) : ℤ) : ℝ)| ≤ exp (p.X ^ 2) := by
  refine le_trans ?_ (p.modulus_small ℓ)
  have h : 0 < ((ℓ.val ^ p.s : ℕ) : ℤ) := by exact_mod_cast pow_pos (p.prime ℓ).pos p.s
  exact_mod_cast (abs_of_nonneg (Int.emod_nonneg z h.ne')).le.trans
    (Int.emod_lt_of_pos z h).le

lemma tiny_reduce (ℓ : p.primes) (x : G p.s ℤ) :
    Tiny (p.X ^ 2) (reduce ℓ x) := by
  apply Tiny.of_entry (sq_nonneg _)
  intro r
  rw [reduce, entry_ofEntry]
  exact p.small_mod ℓ _

end OAI.NumberTheory.ABC.Effective.Params
