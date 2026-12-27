module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Signal

/-!
# The explicit formula as an interface

Combines arithmetic, analysis, and the spectral bounds. Abstracts
both the abelian variety case and the projected case.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

open BSDSpec Abelian BSDSpec.Sonar
open Filter Set MeasureTheory
open scoped Topology ContDiff ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
variable {ι : Type}

/-- Weil bound and degree control. -/
structure WellTuned (P : Polynomial ℂ) (q d : ℕ) : Prop where
  coeff : P.coeff 0 = 1
  degree : (reciprocalRoots P).card ≤ d
  norm_le : ∀ a ∈ reciprocalRoots P, ‖a‖ ≤ Real.sqrt q

/-- Finite multiplicities for the norms of prime powers. -/
structure Band (q : ι → ℕ) : Prop where
  two_le (v) : 2 ≤ q v
  thin : ∃ d : ℕ, ∀ n (s : Finset (ι × ℕ)), (∀ i ∈ s, size q i = n) → s.card ≤ d

structure Carrier (q : ι → ℕ) (t : ι → ℕ → ℂ) : Prop extends Band q where
  weil : ∃ C : ℝ, ∀ (i : ι × ℕ), ‖t i.1 (i.2+1)‖ ≤ C * Real.sqrt (size q i)

section

variable (q : ι → ℕ)

/-- Coefficient in negative Euler logarithm at center. -/
def amp (t : ι → ℕ → ℂ) (i : ι × ℕ) : ℂ :=
  -t i.1 (i.2+1) / (i.2+1 : ℂ) / size q i

/-- Sharp sum of negative logs through time y (all powers at own cutoff). -/
def stream (t : ι → ℕ → ℂ) (y : ℝ) : ℂ :=
  ∑ᶠ i, if time q i ≤ y then amp q t i else 0

end

/-- Euler logarithm in absolute convergence. -/
def Played (D : EulerProduct K) : Prop :=
  ∀ z : ℂ, 1/2 < z.re →
    ∃ u : ℂ,
      HasSum (fun i => amp q (tones D) i * Complex.exp (-z * time q i)) u ∧
      Complex.exp (-u) = D.L (1+z)

structure Radio (q : ι → ℕ) (t : ι → ℕ → ℂ) (m : ℂ → ℝ) : Prop extends Carrier q t where
  finite : ∀ E : Set ℂ, IsCompact E → (E ∩ Function.support m).Finite
  weak_left : ∀ z, m z ≠ 0 → z.re ≤ 1/2
  loud : ∃ (d : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ y R : ℝ,
    C * (1 + Real.log (2 + Real.log (2+|y|))) ^ d ≤ R →
      ∑ᶠ z ∈ Metric.closedBall (Complex.I * y) R, |m z| ≤ C * R * (R + Real.log (2+|y|))
  play : ∀ φ : ℝ → ℂ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 →
    (∃ C : ℝ, ∀ y : ℝ, ‖lap φ (1 + Complex.I * y)‖ ≤ C / (1 + |y|)^6) →
    HasSum (fun z => m z * lap φ z) (∑ᶠ i, atom q t i * φ (time q i))

structure Beacon (q : ι → ℕ) (t : ι → ℕ → ℂ) (m : ℂ → ℝ) : Prop extends Radio q t m where
  left : ∀ z, m z ≠ 0 → z.re ≤ 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar
