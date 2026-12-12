module

public import Mathlib

/-! # Effective abc and the optimal multiplier -/

@[expose] public section

namespace OAI.NumberTheory.ABC

/-- The product of the distinct prime divisors. -/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

namespace Effective

/-! ## Constants -/

/-- The radical saving parameter for exponent increment δ. -/
noncomputable def eta (δ : ℝ) : ℝ := δ / (1 + 2 * δ)

/-- The Witt length parameter for the explicit bound. -/
noncomputable def wittLength (η : ℝ) : ℕ := 2 ^ ⌈64000 / η⌉₊

/-- The digit count for the explicit bound. -/
noncomputable def digitCount (η : ℝ) : ℕ := 2 ^ ((wittLength η) ^ 50)

/-- The height threshold. -/
noncomputable def heightThreshold (η : ℝ) : ℕ := 2 ^ ((digitCount η) ^ 3)

/-- The cutoff and a valid multiplier for exponent increment `δ`. -/
noncomputable def cutoff (δ : ℝ) : ℕ := 3 ^ heightThreshold (eta δ)

/-! ## The optimum -/

/-- Ordered triples (a, b, c). -/
abbrev RawTriple := ℕ × ℕ × ℕ

/-- Primitive positive triples, with no ordering condition on the two summands. -/
abbrev Admissible (t : RawTriple) : Prop :=
  0 < t.1 ∧ 0 < t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧ Nat.Coprime t.1 t.2.1

/-- The finite search space with c strictly below the cutoff. -/
def cut (δ : ℝ) : Set RawTriple := {t | Admissible t ∧ t.2.2 < cutoff δ}

/-- Ratio used to compare triples. -/
noncomputable def ratio (δ : ℝ) (t : RawTriple) : ℝ :=
  (t.2.2 : ℝ) / (radical (t.1 * t.2.1 * t.2.2) : ℝ) ^ (1 + δ)

/-- The supremum of the ratios below the cutoff. -/
noncomputable def optimum (δ : ℝ) : ℝ := sSup (ratio δ '' cut δ)

/-- Multipliers that work for all triples. -/
def multipliers (δ : ℝ) : Set ℝ :=
  {C | ∀ a b c : ℕ, Admissible (a, b, c) →
    (c : ℝ) ≤ C * (radical (a * b * c) : ℝ) ^ (1 + δ)}

/-- Above the height threshold, the logarithm of the radical exceeds
`(1 - η) * log c`. -/
theorem log_radical_bound :
  ∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (heightThreshold η : ℝ) ≤ Real.log c →
    (1 - η) * Real.log c < Real.log (radical (a * b * c)) := by
  sorry

/-- The explicit abc inequality for any positive real exponent increment. -/
theorem explicit_abc_bound (δ : ℝ) (hδ : 0 < δ) (a b c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hadd : a + b = c) (hcop : Nat.Coprime a b) :
    (c : ℝ) ≤ (cutoff δ : ℝ) * (radical (a * b * c) : ℝ) ^ (1 + δ) := by
  sorry

/-- Every admissible triple at or beyond the cutoff has smaller ratio than `(1, 1, 2)`. -/
theorem strict_cutoff (δ : ℝ) (hδ : 0 < δ) (t : RawTriple)
    (ht : Admissible t) (hc : cutoff δ ≤ t.2.2) :
    ratio δ t < ratio δ (1, 1, 2) := by
  sorry

/-- The least valid multiplier is attained by a triple below the cutoff. -/
theorem optimal_multiplier (δ : ℝ) (hδ : 0 < δ) :
    (cut δ).Finite ∧ 0 < optimum δ ∧ IsLeast (multipliers δ) (optimum δ) ∧
      IsGreatest (ratio δ '' cut δ) (optimum δ) := by
  sorry

/-- For positive rational increments the cutoff and all maximizing triples are
uniformly primitive recursive. -/
theorem primrec_maximizers :
    ∃ (limit : ℕ → ℕ → ℕ) (best : ℕ → ℕ → List RawTriple),
      Primrec₂ limit ∧ Primrec₂ best ∧ ∀ p q : ℕ, 0 < p → 0 < q →
        let δ := (p : ℝ) / q
        limit p q = cutoff δ ∧ best p q ≠ [] ∧
        ∀ t, t ∈ best p q ↔ Admissible t ∧ ratio δ t = optimum δ := by
  sorry

/-- For increment `p/q`, primitive recursive functions compute the rational
`q`-th power of the optimum and its dyadic approximations at every precision. -/
theorem primrec_optimum :
    ∃ (power : ℕ → ℕ → ℕ × ℕ) (digits : ℕ × ℕ → ℕ → ℕ),
      Primrec₂ power ∧ Primrec₂ digits ∧ ∀ p q : ℕ, 0 < p → 0 < q →
        let δ := (p : ℝ) / q
        let v := power p q
        0 < v.2 ∧ optimum δ ^ q = (v.1 : ℝ) / v.2 ∧
        optimum δ = ((v.1 : ℝ) / v.2) ^ ((q : ℝ)⁻¹) ∧
        ∀ n : ℕ, digits (p, q) n = ⌊optimum δ * 2 ^ n⌋₊ := by
  sorry

end Effective

end OAI.NumberTheory.ABC
