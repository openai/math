module

public import OAI.NumberTheory.Langlands.EulerData.Spectrum
public import OAI.NumberTheory.Langlands.EulerData.CountWeight

/-!
# Uniform count proposition
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData

/-- Absolute implied constant; count in intervals of length two. -/
def UniformCount : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {K : Type} [Field K] [NumberField K] {D : EulerData K} {m b : ℝ → ℕ},
    D.CountParams b → D.HasSpectrum m b → ∀ (T : ℝ) (s : Finset ℝ), (∀ t ∈ s, |t - T| ≤ 1) →
    (∑ t ∈ s, (m t : ℝ)) ≤ C * D.countWeight T

end OAI.NumberTheory.Langlands.EulerData
