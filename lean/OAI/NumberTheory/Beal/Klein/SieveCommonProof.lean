module

public import OAI.NumberTheory.Beal.Klein.SieveCommon
public import OAI.NumberTheory.Beal.Pair.SieveProof

/-! # Soundness lemmas for `SieveCommon.lean` -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Klein.Sieve
open OAI.NumberTheory.Beal.Pair

theorem tile_bit {period width mask i : ℕ} (hp : 0 < period) (hi : i < width)
    (hb : mask.testBit (i%period)) :
    (tile period width mask).testBit i := by
  rw [tile, Nat.testBit_and, Bool.and_eq_true]
  refine ⟨?_, testBit_low hi⟩
  have hi' : i < period * (width/period + 1) := by
    rw [mul_add, mul_one]
    have := Nat.mod_add_div width period
    have := Nat.mod_lt width hp
    omega
  have hw : mask &&& low period < 2^period := by
    apply lt_of_le_of_lt Nat.and_le_right
    rw [low_eq]
    have := Nat.two_pow_pos period
    omega
  rw [copies_bit hp hw hi', Nat.testBit_and, Bool.and_eq_true]
  exact ⟨hb, testBit_low (Nat.mod_lt i hp)⟩

theorem bits_bit {n i : ℕ} {f : ℕ → Bool} (hi : i < n) (h : f i) :
    (bits n f).testBit i := by
  unfold bits
  apply unionBit hi
  rw [h, Bool.cond_true]
  change (1 <<< i).testBit i = true
  rw [Nat.one_shiftLeft]
  exact Nat.testBit_two_pow_self

theorem memo_eq (f : ℕ → ℕ) (i : ℕ) : memo f i = f i := rfl

theorem loop_ok {n i : ℕ} {f : ℕ → Bool} (h : loop n f) (hi : i < n) : f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (loop n f && f n) = true at h
    rw [Bool.and_eq_true] at h
    by_cases he : i = n
    · exact he ▸ h.2
    exact ih h.1 (by omega)

theorem tasks_ok {α : Type} {check : α → Bool} {l : List α} (h : tasks check l)
    {a : α} (ha : a ∈ l) : check a := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    change check b = true ∧ tasks check l at h
    rcases List.mem_cons.mp ha with rfl | hm
    · exact h.1
    · exact ih h.2 hm

theorem cast_res {p : ℕ} (hp : 0 < p) (x : ℤ) : (residue p x : ZMod p) = x := by
  have h : (residue p x : ℤ) = x % p :=
    Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))
  simpa using congrArg (fun v : ℤ => (v : ZMod p)) h

theorem ifPower_ok {d depth y : ℕ} {x : ℤ} {k : ℕ → Bool}
    (h : ifPower d depth x k) (hd : d ≠ 0) (he : (y : ℤ)^d = x) :
    k y := by
  have h0 : ¬ x < 0 := by rw [← he]; exact not_lt_of_ge (pow_nonneg (by omega) _)
  have hn : y^d = x.toNat := by
    rw [← he, ← Nat.cast_pow, Int.toNat_natCast]
  unfold ifPower at h
  dsimp only at h
  generalize bisect d _ depth 0 = a at h
  simp [h0, ← hn] at h
  rcases h with ⟨ha,hk⟩ | ⟨h₁,h₂⟩
  · exact (Nat.pow_left_inj hd).mp ha ▸ hk
  · rcases le_or_gt y a with hy | hy
    · exact (not_lt_of_ge (Nat.pow_le_pow_left hy _) h₁).elim
    · exact (not_lt_of_ge (Nat.pow_le_pow_left hy _) h₂).elim

end OAI.NumberTheory.Beal.Klein.Sieve
