module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.StatementsRecoveryTarget
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Observation


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Discrepancy

open Filter Real

/-- The box has more than k distinct discrepancies; moreover
against k sparse mass changes the discrepancy has test seminorm
strictly above h. -/
structure Signal (m : ℂ → ℝ) (S : Set ℂ) (k h : ℝ) : Prop where
  count : ∃ A : Finset ℂ, k < A.card ∧ ∀ z ∈ A, z ∈ S ∧ m z ≠ 0
  test (K : Finset ℂ) : K.card ≤ k → ∃ f : ℂ → ℝ,
    Test S 1 f ∧ (∀ z ∈ K, f z = 0) ∧ h < ∑' z, m z * f z

/-- Positive discrepancy, for zero ordinates. -/
structure Flare (m : ℝ → ℝ) (S : Set ℝ) (k h : ℝ) : Prop where
  count : ∃ A : Finset ℝ, k < A.card ∧ ∀ y ∈ A, y ∈ S ∧ 0 < m y
  test (K : Finset ℝ) : K.card ≤ k → ∃ f : ℝ → ℝ,
    (∀ y, 0 ≤ f y) ∧ Test S 1 f ∧ (∀ y ∈ K, f y = 0) ∧ h < ∑' y, m y * f y

def SegmentPrior (m : ℂ → ℝ) (M : ℕ) (Y R L : ℝ) : Prop :=
  ∃ s ≤ R * exp L, HasSum (fun z =>
    |m z| / (1 + Metric.infDist z ((fun y : ℝ => Complex.I * y) '' window Y R))^M) s

structure Results : Prop where
  segment (T U : Target) : ¬ T.A.Isogenous U.A →
    ∃ c > 0, ∀ M : ℕ, ∀ᶠ R : ℝ in atTop, ∀ Y D L : ℝ,
      1 ≤ L → SegmentPrior (T.m - U.m) M Y R L →
      10^10 * ((M:ℝ)+1) * L ≤ log R * min R D →
      Signal (T.m - U.m) (box Y R D) (c * R * log R) (c * R)
  strip (T U : Target) : ¬ T.A.Isogenous U.A →
    ∃ c > 0, ∀ᶠ R : ℝ in atTop,
      Signal (T.m - U.m) (box (3*R) R (10^12 * log (log R) / log R))
        (c * R * log R) (c * R)
  elliptic (r : ℕ) (E : Fin r → Target) :
    (∀ j, (E j).g = 1) → (∀ i j, i ≠ j → ¬ (E i).A.Isogenous (E j).A) →
    ∃ c > 0, ∀ᶠ B : ℝ in atTop, ∀ (Y : ℝ) (α : Fin r → ℝ),
      (∑ j, α j ^ 2) = 1 → 0 ≤ ∑ j, α j →
      Flare (fun y => ∑ j, α j * (E j).m (Complex.I * y))
        (window Y (log (log (log (20+|Y|))) / π + B)) (c * B * log B) (c * B)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Discrepancy
