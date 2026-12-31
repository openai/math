module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge.Bound

/-!
# General ridge chart

For the comparison take **one** Chart; it determines bins for each radius.
They can also leave an uncovered boundary strip, besides the upper tail.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge
open Real (log)

/-- A positive number of coarse slope bins per octave, horizontal scale
factor `m ≥ 1`, and first index to use at each radius. -/
structure Chart (J : ℕ) where
  H : ℕ
  m : ℝ
  g : ℕ → ℕ
  pos : 0 < H
  one_le : 1 ≤ m
  first {j} : j < J → g j < H
  starts {j} : j < J → alpha J j ≤ m * alpha H (g j)

namespace Chart

variable {J : ℕ} (T : Chart J)

def direct (hJ : 0 < J) : Chart J where
  H := J
  m := 1
  g j := j
  pos := hJ
  one_le := le_rfl
  first h := h
  starts _ := by rw [one_mul]

abbrev bins (j : ℕ) := Finset.Ico (T.g j) (T.H ^ 2)

def z (M : ℝ) : ℕ → ℝ := slope (T.m * M) T.H

def Good (pack : PackPred) (a b M : ℝ) (q N : ℕ) (Y : ℕ → ℕ → Report) : Prop :=
  let z := T.z M
  ∀ j, j < J → ∀ i ∈ T.bins j,
    pack (z i) (z (i+1)) q (alpha J j * a / z (i+1)) (alpha J j * b / z i) N (Y j i)

/-- Bound for horizontal moment on uncovered region. -/
def missed (M : ℝ) (j : ℕ) : ℝ :=
  1 / (2 * alpha J j * M) - 1 / (2 * T.z M (T.g j)) + 1 / (2 * T.z M (T.H^2))

/-- General-charge expression. -/
def cost (d R CI ℓ M : ℝ) (q N : ℕ) (Y : ℕ → ℕ → Report) (j : ℕ) : ℝ :=
  let z := T.z M
  let K := d * log N - q * ℓ
  (∑ i ∈ T.bins j,
      ((Y j i).height + R * (CI * q * z (i+1)) * (K - (Y j i).entropy))
        * aperture (z i) (z (i+1))) +
    R * CI * q *
      (d * log (1 + 2 * (T.H:ℝ)^2) / (2 * alpha J j * M) + K * T.missed M j)

theorem cost_direct (hJ : 0 < J) (d R CI ℓ M : ℝ) (q N Y j) :
    (direct hJ).cost d R CI ℓ M q N Y j = charge d R CI ℓ M J q N Y j := by
  simp only [cost, missed, charge, z, bins, direct, one_mul]
  rw [show 2 * slope M J j = 2 * alpha J j * M by unfold slope; ring,
    sub_self, zero_add, ← mul_div_assoc, mul_one]

theorem good_direct (hJ : 0 < J) (pack a b M q N Y) :
    (direct hJ).Good pack a b M q N Y ↔ Choice pack a b M J q N Y := by
  simp only [Good, z, bins, direct, Choice, one_mul]

end Chart

/-- Full ridge averaging, no growth restriction on J.
The chart can be chosen before wedge bounds M and the models. -/
def Charts : Prop :=
  ∀ d C : ℝ, 1 ≤ d → 1 ≤ C →
  ∃ CF : ℝ, 1 ≤ CF ∧
  ∀ R CI a b ℓ : ℝ, 1 ≤ R → 1 ≤ CI → 0 < a → a < b → ℓ = log (b/a) → ℓ < log 2 →
  ∃ T : ℕ,
  ∀ J q N : ℕ, 0 < J → 0 < q → 0 < N → T ≤ J → T ≤ q →
    log N ≤ CI * q → 2^q ∣ N →
  ∃ G : Chart J, ∀ M : ℝ, 1 ≤ M →
  ∀ S : Model d C, ∃ Y,
    G.Good S.pack a b M q N Y ∧
    (∑ j ∈ Finset.range J, alpha J j ^ 2 * G.cost d R CI ℓ M q N Y j) ≤
      J / (2 * M) * q * (1/a - 1/b) * (log N + CF * q / ℓ^2)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Ridge
