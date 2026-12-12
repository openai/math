module

public import Mathlib

@[expose] public noncomputable section

namespace PadicComplex

/-- The normalized p-adic logarithm takes products of nonzero elements to sums,
agrees with the usual series near 1, and vanishes at `p` and `0`. -/
structure IsLog (p : ℕ) {K : Type*} [NormedField K] (f : K → K) : Prop where
  at_zero : f 0 = 0
  mul {x y : K} : x ≠ 0 → y ≠ 0 → f (x * y) = f x + f y
  at_p : f p = 0
  series {x : K} : ‖x‖ < 1 →
    HasSum (fun n : ℕ => (-1) ^ n * x ^ (n+1) / ((n : K) + 1)) (f (1+x))

/-- The normalized p-adic logarithm on `ℂ_[p]`. -/
def log {p : ℕ} [Fact p.Prime] : ℂ_[p] → ℂ_[p] :=
  Classical.epsilon (IsLog p)

/-- The radius of convergence of the p-adic exponential. -/
def expRadius (p : ℕ) : ℝ :=
  (p : ℝ) ^ (-1 / ((p : ℝ) - 1))

end PadicComplex

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open PadicComplex MvPolynomial

attribute [local instance 2000] Valued.completable

/-- The algebraic numbers, realized inside Cp. -/
abbrev cpAlg (p : ℕ) [Fact p.Prime] := algebraicClosure ℚ ℂ_[p]

/-- Rationally independent p-adic logarithms of algebraic numbers are algebraically independent. -/
theorem algebraicIndependent_logarithms :
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) (a : ι → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) → LinearIndependent ℚ (log ∘ a) →
    AlgebraicIndependent (cpAlg p) (log ∘ a) := by
  sorry

/-- Multiplicative relations modulo roots of powers of `p` generate all polynomial relations. -/
theorem logarithmRelationIdeal :
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] (a : ι → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) →
    RingHom.ker (aeval (R := cpAlg p) (log ∘ a)) =
      Ideal.span {A | ∃ n : ι → ℤ, A = ∑ i : ι, (n i : MvPolynomial ι (cpAlg p)) * X i ∧
        ∃ m : ℕ, 0 < m ∧ ∃ z : ℤ, (∏ i, a i ^ n i)^m = (p : ℂ_[p]) ^ z} := by
  sorry

/-- A quantitative bound for nonzero polynomial evaluations at independent logarithms. -/
theorem logarithmMeasure :
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Finite ι] (a : ι → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) → LinearIndependent ℚ (log ∘ a) →
    ∀ k : ℕ, 2 ≤ k → ∃ C > (0 : ℝ), ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H →
      ∀ A : MvPolynomial ι ℤ, A ≠ 0 → A.totalDegree ≤ k → (∀ m, ‖A.coeff m‖ ≤ H) →
        aeval (log ∘ a) A ≠ 0 ∧
        -Real.logb 2 ‖aeval (log ∘ a) A‖ ≤ (2 : ℝ) ^ (Real.logb 2 H ^ C) := by
  sorry

/-- The p-adic four exponentials conjecture. -/
theorem fourExponentials :
  ∀ (p : ℕ) [Fact p.Prime] (x y : Fin 2 → ℂ_[p]),
    LinearIndependent ℚ x → LinearIndependent ℚ y →
    (∀ i j, ‖x i * y j‖ < expRadius p) →
    ∃ i j, Transcendental ℚ (NormedSpace.exp (x i * y j)) := by
  sorry

open NumberField

-- Use the additive group instance for the ℤ-module of units modulo torsion.
attribute [local instance 2000] AddCommGroup.toAddCommMonoid

/-- Leopoldt's conjecture for any system of fundamental units.

Fundamental units give a basis of the unit group modulo torsion. -/
theorem leopoldt :
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
    (ι : Type) [Fintype ι] (ε : ι → (𝓞 F)ˣ)
    (B : Module.Basis ι ℤ (Additive ((𝓞 F)ˣ ⧸ Units.torsion F))),
    (∀ i, Additive.ofMul (QuotientGroup.mk (ε i)) = B i) →
    (Matrix.of fun (σ : F →ₐ[ℚ] ℂ_[p]) i => log (σ (ε i))).rank = Units.rank F := by
  sorry

/-- The finite primes of a number field over a given rational prime. -/
abbrev PrimeAbove (F : Type) [Field F] [NumberField F] (p : ℕ) :=
  {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // (p : 𝓞 F) ∈ v.asIdeal}

open Classical in
/-- The logarithms of the local norms of p-units span the sum-zero hyperplane. -/
theorem grossKuzmin_localNormLog (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (x : PrimeAbove F p → ℚ_[p]) :
    let logNorm (u : F) (v : PrimeAbove F p) : ℚ_[p] :=
      Classical.epsilon fun y =>
        algebraMap ℚ_[p] ℂ_[p] y =
          ∑ᶠ σ : F →+* ℂ_[p],
            if ∀ a : 𝓞 F, ‖σ (a : F)‖ < 1 ↔ a ∈ v.val.asIdeal then
              PadicComplex.log (σ u)
            else 0
    x ∈ Submodule.span ℚ_[p] (Set.range
      (fun u : (Algebra.adjoin (𝓞 F) {(p : F)⁻¹})ˣ => logNorm (u.val : F))) ↔
    ∑ᶠ v, x v = 0 := by
  sorry

end OAI.NumberTheory.Transcendence.PadicLogarithms
