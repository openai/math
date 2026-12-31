module

public import OAI.NumberTheory.Langlands.LevelAPI

/-! # Two conventions for transitions -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion

open FundamentalCurve Filter TimeGroup

variable {B : Base} [B.Valid] [B.R.NeutralTensor]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H]
    [BorelSpace H] [IsCompactLie H]
    {m : PrimeMotion B.P G} {n : PrimeMotion B.P H}

theorem IsLevel.transition_iff_cofinite [TransitionAPI]
    (hm : m.IsLevel) (hn : n.IsLevel)
    (hcm : m.retained ∈ cofinite) (hcn : n.retained ∈ cofinite)
    (u : TimeGroup G →ₜ* TimeGroup H) :
    m.Transition n u ↔ TimePreserving u ∧
      ∀ᶠ p in cofinite, ∀ e, u (m.alpha p e) = n.alpha p e := by
  refine ⟨fun h => ⟨h.toTimePreserving, ?_⟩,
    fun h => ⟨h.1, h.2.filter_mono cosparse_le_cofinite⟩⟩
  filter_upwards [hcm, hcn] with p h₁ h₂
  exact h.alpha_eq hm hn h₁ h₂

end OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion
