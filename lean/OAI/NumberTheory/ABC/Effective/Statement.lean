module

public import OAI.NumberTheory.ABC.Basic
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Nat.NthRoot.Defs

/-!
# Effective abc and the optimal multiplier

The constants are those of Theorem A of OpenAI, *Effective abc and exceptional
hypersurfaces for higher sums*. The strict logarithmic inequality is the
positive integer case of Theorem B in dimension two.

For any positive numerator and denominator, the theorem gives a finite search for
the optimal multiplier and every triple attaining it. The search returns
the exact rational q-th power of the multiplier, where q is the input
denominator. Integer roots then give dyadic approximations at any precision.

The explicit cutoff is extremely large. Keep it symbolic during elaboration.
-/

@[expose] public section

namespace OAI.NumberTheory.ABC.Effective

/-! ## Constants -/

/-- The radical saving parameter for exponent increment δ. -/
noncomputable def eta (δ : ℝ) : ℝ := δ / (1 + 2 * δ)

/-- The Witt length parameter s in Theorem A. -/
noncomputable def wittLength (η : ℝ) : ℕ := 2 ^ ⌈64000 / η⌉₊

/-- The digit parameter k in Theorem A. -/
noncomputable def digitCount (η : ℝ) : ℕ := 2 ^ ((wittLength η) ^ 50)

/-- The height threshold. -/
noncomputable def heightThreshold (η : ℝ) : ℕ := 2 ^ ((digitCount η) ^ 3)

/-- Threshold and valid multiplier in Theorem A. -/
noncomputable def cutoff (δ : ℝ) : ℕ := 3 ^ heightThreshold (eta δ)

/-- The d = 2 case of Theorem B with exceptional polynomial 1,
specialized to positive integers as needed for Theorem A. -/
def LogRadicalBound : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 2 → ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (heightThreshold η : ℝ) ≤ Real.log c →
    (1 - η) * Real.log c < Real.log (radical (a * b * c))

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

/-! ## Algorithm -/

/-- Compute the cutoff for δ = p/q. -/
def threshold (p q : ℕ) : ℕ :=
  let e := (64000 * (q + 2 * p) + p - 1) / p
  let s0 := 2 ^ e
  let k0 := 2 ^ (s0 ^ 50)
  let h0 := 2 ^ (k0 ^ 3)
  3 ^ h0

/-- Admissible triples up to a strict cutoff on c. -/
def candidates (n : ℕ) : List RawTriple :=
  let r := List.range n
  let ts := r.flatMap (fun a => r.map (fun b => (a, b, a + b)))
  ts.filter (fun t => decide (Admissible t ∧ t.2.2 < n))

/-- Integer powers to represent the q-th power of a ratio. -/
def powerCode (p q : ℕ) (t : RawTriple) : ℕ × ℕ :=
  (t.2.2 ^ q, radical (t.1 * t.2.1 * t.2.2) ^ (p + q))

/-- Test if the ratio for t is at most that for u. -/
def compareLE (p q : ℕ) (t u : RawTriple) : Bool :=
  let x := powerCode p q t
  let y := powerCode p q u
  decide (x.1 * y.2 ≤ y.1 * x.2)

/-- Enumerate all maximizing triples. -/
def winners (p q : ℕ) : List RawTriple :=
  let cs := candidates (threshold p q)
  cs.filter (fun t => cs.all (fun u => compareLE p q u t))

/-- A fraction representing the q-th power of the optimum. -/
def maximumPower (p q : ℕ) : ℕ × ℕ :=
  powerCode p q ((winners p q).headD (1, 1, 2))

/-- Dyadic approximation numerator at precision n. -/
def dyadic (q : ℕ) (v : ℕ × ℕ) (n : ℕ) : ℕ :=
  Nat.nthRoot q (v.1 * (2 ^ n) ^ q / v.2)

/-- Theorem A with the strict comparison and the effective optimal multiplier. -/
structure EffectiveBound : Prop where
  /-- The explicit bound. -/
  bound : ∀ δ : ℝ, 0 < δ → ∀ a b c : ℕ, 0 < a → 0 < b →
      a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ (cutoff δ : ℝ) * (radical (a * b * c) : ℝ) ^ (1 + δ)
  /-- Beyond or at the threshold. -/
  strict : ∀ δ : ℝ, 0 < δ → ∀ a b c : ℕ, Admissible (a, b, c) →
      cutoff δ ≤ c → ratio δ (a, b, c) < ratio δ (1, 1, 2)
  /-- The least multiplier is the finite maximum. -/
  optimal : ∀ δ : ℝ, 0 < δ →
      (cut δ).Finite ∧ 0 < optimum δ ∧
      IsLeast (multipliers δ) (optimum δ) ∧
      IsGreatest (ratio δ '' cut δ) (optimum δ)
  /-- Input convention covers all positive rationals. -/
  inputs : ∀ δ : ℚ, 0 < δ →
      0 < δ.num.natAbs ∧ 0 < δ.den ∧
      (δ : ℝ) = (δ.num.natAbs : ℝ) / δ.den
  /-- The algorithm computes the cutoff exactly. -/
  threshold_eq : ∀ p q : ℕ, 0 < p → 0 < q →
      threshold p q = cutoff ((p : ℝ) / q)
  /-- The comparison is exact for any two admissible triples. -/
  comparison : ∀ p q : ℕ, 0 < p → 0 < q →
      let δ := (p : ℝ) / q
      ∀ t u : RawTriple, Admissible t → Admissible u →
        (compareLE p q t u = true ↔ ratio δ t ≤ ratio δ u)
  /-- The nonempty list gives precisely the maximizing triples. -/
  enumeration : ∀ p q : ℕ, 0 < p → 0 < q →
      let δ := (p : ℝ) / q
      winners p q ≠ [] ∧
      ∀ t, t ∈ winners p q ↔ Admissible t ∧ ratio δ t = optimum δ
  /-- The code determines the exact optimum and each dyadic approximation. -/
  value : ∀ p q : ℕ, 0 < p → 0 < q →
      let δ := (p : ℝ) / q
      let v := maximumPower p q
      0 < v.2 ∧
      optimum δ ^ q = (v.1 : ℝ) / v.2 ∧
      optimum δ = ((v.1 : ℝ) / v.2) ^ ((q : ℝ)⁻¹) ∧
      ∀ n : ℕ, dyadic q v n = ⌊optimum δ * 2 ^ n⌋₊
  /-- Uniform computability. -/
  effective :
      Primrec₂ threshold ∧
      Primrec₂ winners ∧
      Primrec₂ maximumPower ∧
      Primrec (fun x : ℕ × (ℕ × ℕ) × ℕ => dyadic x.1 x.2.1 x.2.2)

/-! ## Maximizing pairs -/

/-- Positive coprime summands. -/
def AllowedPair (t : ℕ × ℕ) : Prop :=
  0 < t.1 ∧ 0 < t.2 ∧ Nat.Coprime t.1 t.2

/-- The abc ratio for a pair of summands and their sum. -/
noncomputable def pairRatio (δ : ℝ) (t : ℕ × ℕ) : ℝ :=
  ratio δ (t.1, t.2, t.1 + t.2)

end OAI.NumberTheory.ABC.Effective
