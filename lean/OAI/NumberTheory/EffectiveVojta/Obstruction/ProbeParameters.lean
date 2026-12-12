module

public import OAI.NumberTheory.ABC.Scale

/-!
# Parameters for the one-target obstruction

`ProbeParameters` specifies the scales, the height `H` and the auxiliary primes
in the arithmetic obstruction `ProbeObstruction`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction

open Real (exp log)

/-- Fixed-scale parameters for the one-target obstruction. -/
structure ProbeParameters where
  /-- `σ.S`: master scale for radii, savings, Witt length etc.;
  `σ.n`: number of channels; `σ.N`: number of labels. -/
  σ : OAI.NumberTheory.ABC.Scale
  /-- Witt length. -/
  s : ℕ
  s_lo : 10 ^ 6 ≤ s
  s_hi : s ≤ σ.S
  /-- Digit parameter. -/
  K : ℝ
  K_lo : exp (exp (exp σ.S)) ≤ K
  n_lo : exp K ≤ σ.n
  /-- Height. -/
  H : ℝ
  H_lo : exp (exp σ.n) ≤ H
  /-- Target label. Every other label is called a helper. -/
  star : Fin σ.N
  /-- Simulation prime assigned to each helper.
  (Value at the target irrelevant.) -/
  prime : Fin σ.N → ℕ
  prime_prime : ∀ i, i ≠ star → (prime i).Prime
  prime_distinct : ∀ i j, i ≠ star → j ≠ star → i ≠ j → prime i ≠ prime j
  prime_lo : ∀ i, i ≠ star → exp (-400 * (σ.n * σ.B)) * H ≤ log (prime i)
  prime_hi : ∀ i, i ≠ star → log (prime i) ≤ exp (-399 * (σ.n * σ.B)) * H

/-- Governs the helper count and activation length. -/
def ProbeParameters.X (P : ProbeParameters) : ℝ := P.σ.n * P.σ.B

/-- Simulation precision (`prime i`-adic) at degree parameter `T`. -/
def ProbeParameters.prec (P : ProbeParameters) (T : ℕ) : ℕ :=
  ⌊exp (-10 * P.X) * T⌋₊

end OAI.NumberTheory.EffectiveVojta.Obstruction
