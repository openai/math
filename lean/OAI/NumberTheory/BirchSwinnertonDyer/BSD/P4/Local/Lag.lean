module
public import Mathlib.Order.Monotone.Basic

/-!
# Lag for the Rees disk

We lag a linear rate bound of p-adic descent by an additive
number of steps, except at zero precision.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local

def lag (h n : ℕ) : ℕ := if n = 0 then 0 else n+h

variable (h : ℕ)

@[simp] lemma lag_zero : lag h 0 = 0 := by simp [lag]

lemma lag_pos {n} (hn : 0 < n) : lag h n = n+h := by simp [lag,hn.ne']

@[simp] lemma lag_succ (n) : lag h (n+1) = n+1+h :=
  lag_pos _ (Nat.succ_pos n)

lemma le_lag (n) : n ≤ lag h n := by
  unfold lag; split <;> omega

lemma lag_strictMono : StrictMono (lag h) := by
  intro m n lt
  rw [lag_pos _ (Nat.zero_le m |>.trans_lt lt), lag]
  split <;> omega

lemma lag_mono : Monotone (lag h) := (lag_strictMono h).monotone

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Local
