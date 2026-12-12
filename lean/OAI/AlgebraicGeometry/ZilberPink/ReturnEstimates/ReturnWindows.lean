module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Request
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.DiskRecentering

/-!
# Window interface

The window-strength goals we need for returns.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

variable [M : World] [Arith M]

def UnitWindow : Prop :=
  ∀ {i : Ix}, StdArity i →
    ∃ H ρ : ★ ℝ, Limited H ∧ 1 ≤ H ∧ 0 < ρ ∧ Limited (ρ⁻¹) ∧
      ☆(Packets (Metric.ball (0 : i.α → ℂ) 1) H ρ)

def LargeWindow : Prop :=
  ∀ {u : ★ ℝ}, Huge u → ∀ {i : Ix}, StdArity i →
    ∀ {z : Space i}, FreeAt (.low u) z → Pays (.poly u) z →
    ∀ {D}, Poly u D → ∀ {q}, Subpower u q → 1 ≤ q →
    ∃ k η L H ρ : ★ ℝ,
      Huge k ∧ D ≤ k ∧
      Limited η ∧ st η ∈ Set.Ioo 0 1 ∧
      (∀ n : ℕ, n * k ≤ L) ∧
      0 < ρ ∧ q^3 * H ≤ ρ * k^(1-η) ∧
      ☆(Reaches (Metric.ball z (Real.exp (-(L+L)))) H ρ)

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
