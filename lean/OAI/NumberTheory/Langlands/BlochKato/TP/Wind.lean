module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Rotor.PreludeRotor

/-!
# Positive-wind data

Two requirements for matching arithmetic/archimedean coefficient systems.
* Block-trace at positive winding j, common **matrix-valued** integer.
* A recurrence of length n, expressing a movement at winding 0 in
  terms of n movements at positive winding increments. Here we arrange
  **scalar** integer coefficients by taking the characteristic
  polynomial over all conjugates. The price for attempting this backwards
  recurrence can be a q-power denominator, indicated by k.

Here q is any good prime at which these data are requested.
All heights are required to be at most exponential in the winding delay.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Rotor

structure Wind (I : Type) where
  trace : Nat.Primes → ℕ → Matrix I I ℤ
  n : ℕ
  pos : 0 < n
  k : ℕ
  coef : Nat.Primes → Fin n → ℤ
  C : ℕ

namespace Wind

open ArithmeticGeometry.Langlands

variable {I : Type} (W : Wind I)

structure Fair (q : Nat.Primes) : Prop where
  coef (i : Fin W.n) : |W.coef q i| ≤ (q.val : ℤ) ^ W.C
  trace (j : ℕ) (a b : I) : |W.trace q j a b| ≤ (q.val : ℤ) ^ (W.C * (j + 1))

variable {K : Type} {p : ℕ} [Fact p.Prime] {D : Type} [Fintype D]
    (R : Rotor K p (D × I)) (q : Nat.Primes)

/-- Archimedean positive-wind rules hold, for movements from a family
of possible windings, at q. -/
structure XAt [Group K] (hit : ℕ → TimeGroup K → Prop) : Prop where
  trace (j : ℕ) (z : TimeGroup K) : hit j z →
    sumDiag (R.X z) = (W.trace q j).map (Int.cast (R := ℝ))
  recurs (z : Fin (W.n + 1) → TimeGroup K) :
    (∀ i j : Fin (W.n + 1), i < j → hit (j.val - i.val) (z j / z i)) →
    (q.val ^ W.k) • R.X (z 0) =
      ∑ i : Fin W.n, W.coef q i • R.X (z i.succ)

/-- p-adic positive-wind rules hold at q, for a given Frobenius element. -/
structure PAt [DecidableEq D] [DecidableEq I] (σ : AbsGal ℚ) : Prop where
  trace (j : ℕ) :
    sumDiag (R.P (σ ^ j)) = (W.trace q j).map (Int.cast (R := ℤ_[p]))
  recurs :
    (q.val ^ W.k) • (1 : Matrix (D × I) (D × I) ℤ_[p]) =
      ∑ i : Fin W.n, W.coef q i • R.P (σ ^ (i.val+1))

variable [DecidableEq I]

def tate (r : ℕ) : Wind I where
  trace q j := ((q.val : ℤ) ^ j)^r • (1 : Matrix I I ℤ)
  n := 1
  pos := by omega
  k := r
  coef _ _ := 1
  C := r

theorem fair_tate (r : ℕ) : (tate (I := I) r).Fair q where
  coef _ := by
    have : (1 : ℤ) ≤ q.val := by exact_mod_cast q.property.one_lt.le
    simpa [tate] using one_le_pow₀ (n := r) this
  trace j a b := by
    have : (1 : ℤ) ≤ q.val := by exact_mod_cast q.property.one_lt.le
    simp only [tate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split
    · rw [mul_one, abs_of_nonneg (by positivity), ← pow_mul, mul_comm j r]
      exact pow_le_pow_right₀ this (Nat.mul_le_mul_left _ (Nat.le_succ _))
    · rw [mul_zero, abs_zero]
      positivity

theorem xAt_tate [Group K] (r : ℕ) (hit : ℕ → TimeGroup K → Prop)
    (h : ∀ j z, hit j z → TimeGroup.scale z = (q.val : ℝ) ^ j) :
    (tate r).XAt (Rotor.tate K p (Unit × I) r) q hit where
  trace j z hz := by
    ext i k
    simp only [Matrix.map_apply, tate, Matrix.smul_apply]
    simp [sumDiag, Rotor.tate, twist, Rotor.trivial, h j z hz, Matrix.one_apply]
  recurs z hz := by
    change Fin 2 → TimeGroup K at z
    have hj := h _ _ (hz (0 : Fin 2) (1 : Fin 2) (show (0 : Fin 2) < 1 from by decide))
    have he : TimeGroup.scale (z 1) = (q.val : ℝ) * TimeGroup.scale (z 0) := by
      rw [TimeGroup.scale_div] at hj
      simpa using (div_eq_iff (TimeGroup.scale_ne_zero _)).mp hj
    rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_pow]
    change (q.val : ℝ)^r • (Rotor.tate K p (Unit × I) r).X (z 0) =
      ∑ i : Fin 1, (1 : ℤ) • (Rotor.tate K p (Unit × I) r).X (z i.succ)
    rw [Fin.sum_univ_one]
    simp only [one_smul, Fin.succ_zero_eq_one, Rotor.tate,
      twist, Rotor.trivial, he, mul_pow, smul_smul]

set_option backward.isDefEq.respectTransparency.types false in
theorem pAt_tate (r : ℕ) (σ : AbsGal ℚ)
    (h : (cyclo ℚ p σ : ℤ_[p]) = q.val) :
    (tate r).PAt (Rotor.tate K p (Unit × I) r) q σ where
  trace j := by
    ext i k
    simp only [Matrix.map_apply, tate, Matrix.smul_apply]
    simp [sumDiag, Rotor.tate, twist, Rotor.trivial, h, Matrix.one_apply]
  recurs := by
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]
    simp [tate, Rotor.tate, twist, Rotor.trivial, h]

end Wind
end OAI.NumberTheory.Langlands.BlochKato.TP
