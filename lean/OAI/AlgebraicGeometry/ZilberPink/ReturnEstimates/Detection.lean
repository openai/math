module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.ReturnWindows

/-! A high beam near normalized parameters. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

variable [M : World] [Arith M]

def Lit (v : ★ ℝ) {i : Ix} (a : Space i) : Prop :=
  ∀ {T}, Subpower v T → 1 ≤ T → ∀ p : ZPoly i, ☆(p ≠ 0 ∧ SizeBound T p) →
    ∃ B, Poly v B ∧ sExp (-B) ≤ ☆(‖MvPolynomial.aeval a p‖)

structure RadiusBounds (k η K H ρ : ★ ℝ) : Prop where
  huge : Huge k
  limited : Limited η
  interior : st η ∈ Set.Ioo 0 1
  far (n : ℕ) : n*k ≤ K
  height : 1 ≤ H
  mass : 0 < ρ
  saves {A} : Subpower k A → A*H ≤ ρ * k^(1-η)

def ProbeEstimates : Prop :=
  ∀ {v : ★ ℝ}, Huge v → ∀ {i : Ix}, StdArity i →
    ∀ a : Space i, ☆(‖a‖ ≤ 3 ∧ ∀ j, 1 ≤ (a j).im) → Lit v a →
      ∀ {D}, Poly v D →
      ∃ k η K H ρ, v ≤ k ∧ D ≤ k ∧ RadiusBounds k η K H ρ ∧ ☆(Packets (omega a (2*K)) H ρ)

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
