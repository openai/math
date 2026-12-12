module

public import Mathlib

@[expose] public noncomputable section

namespace OAI.NumberTheory.Vojta

def normalizedLogDiscriminant (F : Type) [Field F] [NumberField F] : ℝ :=
  Real.log |NumberField.discr F| / Module.finrank ℚ F

namespace Unbounded

open NumberField IsDedekindDomain

/-- Base-field cost Bᵤ(F). -/
def cost (u : ℝ) (F : Type) [Field F] [NumberField F] : ℝ :=
  (Module.finrank ℚ F : ℝ) ^ u * (1 + normalizedLogDiscriminant F)

/-- Relative ramification T(E/F). -/
def charge (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] : ℝ :=
  (∑ᶠ w : HeightOneSpectrum (𝓞 E),
    ((w.asIdeal.ramificationIdx (𝓞 F) : ℝ) - 1) * Real.log w.asIdeal.absNorm)
    / Module.finrank ℚ E

-- The solution defines `radical` in a separate module with a fresh auxiliary proof cache.
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.setState env {}

variable {ι E : Type} [Field E] [NumberField E]

/-- Absolute logarithmic projective height of a tuple. -/
def tupleHeight (a : ι → E) : ℝ :=
  Height.logHeight a / Module.finrank ℚ E

open Classical in
/-- The logarithmic radical counts each prime with unequal coordinate orders
once, weighting it by the log norm divided by the absolute degree. -/
def radical (a : ι → E) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 E),
    if ∀ i j, v.valuation E (a i) = v.valuation E (a j)
    then 0 else Real.log (Ideal.absNorm v.asIdeal) / Module.finrank ℚ E

/-- Field generated over F by the ratios of coordinates. -/
def ratioField (F : Type) [Field F] {ι E : Type} [Field E] [Algebra F E] (a : ι → E) :
    IntermediateField F E :=
  IntermediateField.adjoin F {x | ∃ i j, a i / a j = x}

/-- Sharp higher abc (Theorem B). -/
theorem sharp_higher_abc :
  ∀ (n : ℕ), 2 ≤ n → ∀ (ε : ℝ), 0 < ε → ∀ (b : ℕ), 1 ≤ b →
    ∃ P : MvPolynomial (Fin n) ℚ,
      P ≠ 0 ∧
      P.IsHomogeneous P.totalDegree ∧
      (n = 2 → P = 1) ∧
      ∀ u : ℝ, 0 < u →
        ∃ C : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
          (a : Fin (n+1) → E),
          ∑ i, a i = 0 →
          (∀ i, a i ≠ 0) →
          MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0 →
          Module.finrank F (ratioField F a) ≤ b →
            tupleHeight a ≤ (1 + ε) * (radical a + charge F E) + C * cost u F := by
  sorry

end Unbounded

end OAI.NumberTheory.Vojta
