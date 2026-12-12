module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ReturnWindows
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ProjectionCost
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.BoundedCost

/-! Unit ball window. -/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

private theorem cheap : Budgeted (fee 3) := by
  unfold fee ebase pbase arm
  fun_prop (disch := positivity)

public theorem unitWindow : ∀ᵂ M, UnitWindow := by
  eventually M =>
  intro i hi
  let n := ☆(Fintype.card i.α)
  have c := ‡cheap _ hi
  obtain ⟨ρ,hρ,b,H,hH,w,l⟩ : ∃ ρ : ★ ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ H ≥ (1 : ★ ℝ),
      ☆(Packets (Metric.ball (0 : i.α → ℂ) 1) H ρ) ∧
      H ≤ ☆(fee 3 n) * ρ := by
    unfold n; transfer
    simpa [Set.mem_Ioc,and_assoc,Nat.card_eq_fintype_card] using unit_cost (ι := i.α)
  exact ⟨H, ρ,
    (SafeBill.limited c).of_le (zero_le_one.trans hH)
      (l.trans (mul_le_of_le_one_right (SafeBill.nonneg c) b)),
    hH, hρ,
    (SafeBill.limited c).of_le (by positivity) (by
      rw [← one_div, div_le_iff₀ hρ]; exact hH.trans l),
    w⟩

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
