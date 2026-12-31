module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Alpha
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Model
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Ridge averaging interface

The version of Paper 1 `measurements:N:ridge` we work with,
assuming `J = O(q)`. Single sign; add two instances for both signs.
We absorb lower-order terms into the constant and keep leading coefficient one.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge

open Real (log)

/-- Endpoint slope of a sector bin. -/
def slope (M : ℝ) (J i : ℕ) : ℝ := M * alpha J i

/-- A choice of packets for all radii and all bins in the wedge
below the tail cutoff. Values outside this indexing set are unused. -/
def Choice (pack : PackPred) (a b M : ℝ) (J q N : ℕ) (Y : ℕ → ℕ → Report) : Prop :=
  let z := slope M J
  ∀ j, j < J → ∀ i ∈ Finset.Ico j (J^2),
    pack (z i) (z (i+1)) q (alpha J j * a / z (i+1)) (alpha J j * b / z i) N (Y j i)

/-- One-sign charge at a radius, taking sector allowances `CI * q * z (i+1)`,
and including remainder terms budgeting for reassembly and the uncovered tail. -/
def charge (d R CI ℓ M : ℝ) (J q N : ℕ) (Y : ℕ → ℕ → Report) (j : ℕ) : ℝ :=
  let z := slope M J
  let K := d * log N - q * ℓ
  (∑ i ∈ Finset.Ico j (J^2),
      ((Y j i).height + R * (CI * q * z (i+1)) * (K - (Y j i).entropy))
        * aperture (z i) (z (i+1))) +
    R * CI * q *
      (d * log (1 + 2 * (J:ℝ)^2) / (2 * alpha J j * M) + K / (2 * z (J^2)))

/-- The claim on existence of a low-charge choice at all large indices. -/
def Bound : Prop :=
  ∀ d C : ℝ, 1 ≤ d → 1 ≤ C →
  ∃ CF : ℝ, 1 ≤ CF ∧
  ∀ R CI a b ℓ : ℝ, 1 ≤ R → 1 ≤ CI → 0 < a → a < b → ℓ = log (b/a) → ℓ < log 2 →
  ∃ T : ℕ,
  ∀ J q N : ℕ, 0 < J → 0 < q → 0 < N → T ≤ J → T ≤ q →
    (J:ℝ) ≤ CI * q → log N ≤ CI * q → 2^q ∣ N →
  ∀ M : ℝ, 1 ≤ M →
  ∀ S : Model d C, ∃ Y,
    Choice S.pack a b M J q N Y ∧
    (∑ j ∈ Finset.range J, alpha J j ^ 2 * charge d R CI ℓ M J q N Y j) ≤
      J / (2 * M) * q * (1/a - 1/b) * (log N + CF * q / ℓ^2)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge
