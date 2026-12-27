module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Coupled
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PeerActual
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.PairLaw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Corner


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

open Common

variable (E : EC ℚ)

theorem twisted_zero :
    ∃ T : EC ℚ, E.Twin T ∧ analyticOrderAt T.entireL 1 = 0 := by
  simpa using E.twin_orders 0 (by simp)

theorem twisted_one :
    ∃ T : EC ℚ, E.Twin T ∧ analyticOrderAt T.entireL 1 = 1 := by
  simpa using E.twin_orders 1 (by simp)

private theorem zero (h : E.entireL 1 ≠ 0) : E.rank = 0 := by
  exact E.rank_zero_corner h

/-- **Rank equality**, using just the relative comparison,
analytic nonvanishing twists, the early corner test, and fixed
geometrically matched algebraic ranks zero and one.
Doesn't use the absolute calibrations. -/
theorem via_twists_ranks :
    E.analyticRank = E.rank ∧ ∃ T₀ T₁ : EC ℚ, E.Twin T₀ ∧ E.Twin T₁ ∧ Coupled T₀ T₁ := by
  obtain ⟨T₀,g₀,h₀⟩ := twisted_zero E
  obtain ⟨T₁,g₁,h₁⟩ := twisted_one E
  rw [T₀.analyticOrderAt_one,Nat.cast_eq_zero] at h₀
  rw [T₁.analyticOrderAt_one,Nat.cast_eq_one] at h₁
  have ht := zero T₀ (T₀.analyticRank_eq_zero.mp h₀)
  obtain ⟨t,h⟩ := pairLaw.via_ranks Star.coupled_five g₀ ht h₀ g₁ h₁
  exact ⟨h,T₀,T₁,g₀,g₁,t⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation
