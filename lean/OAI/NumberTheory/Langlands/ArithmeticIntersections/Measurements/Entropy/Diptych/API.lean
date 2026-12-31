module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Model

/-!
# Packet diptych: a paired band inequality

For an auxiliary shorter closure following the same KRIN method.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Diptych

open Ridge
open Real (log)

def Lyre (pack : PackPred) : Prop :=
  ∀ (a b c d : ℝ) (m n N : ℕ) (X Y : Report) (q : Nat.Primes) (S : Finset Nat.Primes)
    (j : Nat.Primes → ℕ),
    0 < c → c < d → d ≤ a → a < b → d ≤ 2*c → b ≤ q.val * c →
    0 < n → n ≤ m → 0 < N → q.val^m ∣ N → (∀ p ∈ S, p.val^n ∣ N) →
    pack 1 2 m a b N X → pack 1 2 n c d N Y →
    let W := log N
    let μ := m * log (b/a) + n * log (d/c)
    let ν := m * (1/a - 1/b) + n * (1/c - 1/d)
    let r (p : Nat.Primes) := (p.val : ℝ)^j p
    let δ p := ((m:ℝ)-n) * log p.val / r p
    (∑ p ∈ S, n * δ p * max 0 (1 / max c (a / r p) - 1 / min d (b / r p))) ≤
      X.height + Y.height - ν * W + ν * μ +
        (ν + ∑ p ∈ S, δ p / c) * (log 2 + 2*W - μ - X.entropy - Y.entropy)

def LyreExists : Prop := ∃ C, 1 ≤ C ∧ ∃ S : Model 1 C, Lyre S.pack

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Diptych
