module

public import OAI.LieTheory.Langlands.SmoothDefs

/-!
# Distributions on matrix Lie groups

A distribution is a linear functional on smooth compactly supported tests, bounded in a
finite-order norm on each compact set. The finite-order norms use exponential coordinates
(`OAI.LieTheory.Langlands.smoothNorm`).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open LieTheory.Langlands

open scoped ComplexConjugate

variable {G E : Type*} [Group G] [TopologicalSpace G]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Compactly supported smooth test on a group. -/
structure IsGroupTest (f : G → E) : Prop where
  smooth : Smooth f
  hasCompactSupport : HasCompactSupport f

/-- Distribution on a group. Only values on group tests are significant. -/
structure IsGroupDistribution (L : (G → ℂ) → ℂ) : Prop where
  add {f g} : IsGroupTest f → IsGroupTest g → L (f + g) = L f + L g
  smul (c : ℂ) {f} : IsGroupTest f → L (c • f) = c * L f
  bounded {K : Set G} : IsCompact K → ∃ (n : ℕ) (C : ℝ), ∀ ⦃f⦄, IsGroupTest f →
    Function.support f ⊆ K → ‖L f‖ ≤ C * smoothNorm n f

/-- Central distribution. -/
structure IsCentralDistribution (L : (G → ℂ) → ℂ) : Prop extends IsGroupDistribution L where
  central (k : G) {f} : IsGroupTest f → L (fun g => f (k * g * k⁻¹)) = L f

/-- Equality as group distributions. -/
def EqOnTest (L L' : (G → ℂ) → ℂ) : Prop :=
  ∀ ⦃f⦄, IsGroupTest f → L f = L' f

end OAI.NumberTheory.Langlands
