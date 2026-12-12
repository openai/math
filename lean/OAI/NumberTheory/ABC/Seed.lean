module

public import OAI.NumberTheory.ABC.Scale

/-!
# Inputs for the finite obstruction
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ABC

/-- Small integer vectors at separated heights, as in Theorem
'Finite obstruction' (i), at scale `σ`. We choose a power of two `Q`
big enough for polarization, and `σ.n` divisible by `Q^2`. There is no
upper bound on `Q` or `n`; in particular `k` can be fixed before these. -/
structure Seed (σ : Scale) where
  /-- Witt length. -/
  s : ℕ
  s_lo : 10 ^ 6 ≤ s
  s_hi : s ≤ σ.S
  /-- Dimension of the integer-vector input. -/
  Axis : Type
  [axisFin : Fintype Axis]
  [axisDec : DecidableEq Axis]
  [axisNe : Nonempty Axis]
  /-- Power of two big enough for the sign design. -/
  Q : ℕ
  two_le_Q : 2 ≤ Q
  power_two : ∃ l : ℕ, Q = 2 ^ l
  card_le_Q : Fintype.card Axis ≤ Q
  n_mult : Q ^ 2 ∣ σ.n
  /-- Digit parameter. -/
  k : ℝ
  k_lo : Real.exp (σ.S ^ 225) ≤ k
  /-- Integer inputs. -/
  z : Fin σ.N → Axis → ℤ
  /-- Heights. -/
  H : Fin σ.N → ℝ
  H_ge_sq : ∀ i, k ^ 2 ≤ H i
  H_ge_log : ∀ i, k * Real.log (Fintype.card Axis) ≤ H i
  H_sep : ∀ i j, i < j → σ.separation * H i ≤ H j
  small : ∀ i x, |(z i x : ℝ)| ≤ Real.exp (2 * H i / k)

attribute [instance] Seed.axisFin Seed.axisDec Seed.axisNe

end OAI.NumberTheory.ABC
