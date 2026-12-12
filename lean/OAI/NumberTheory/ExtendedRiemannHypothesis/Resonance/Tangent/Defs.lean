module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Data.Finset.Defs

/-!
# Tangent line interface

For Lemma t:transfer (depth transfer), the relevant curvature hypothesis on
the conditioning profile is the availability of supporting lines with
a quantitative gap outside a narrow window. We call such lines tangents.
Only finitely many are needed.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

variable {q : ℕ}

/-- A tangent to the conditioning profile; `t0` is the window center.
The line need not make exact contact at the center. -/
structure Tangent (p : Params q) (ψ : ℝ → ℝ) where
  A : ℝ
  C : ℝ
  t0 : ℝ
  t0_mem : t0 ∈ Set.Icc (1 + p.eta) (q - p.eta)
  A_mem : A ∈ Set.Icc 0 1
  C_nonpos : C ≤ 0
  support : ∀ t ∈ Set.Icc 1 (q : ℝ), A * t + C ≤ ψ t
  gap : ∀ t ∈ Set.Icc 1 (q : ℝ), p.w0 ≤ |t - t0| → A * t + C + p.zeta ≤ ψ t

/-- The profile is bounded by `q` on the band; the contact sets of finitely
many tangents cover its trimmed band. -/
def TangentCover (p : Params q) (ψ : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 1 (q : ℝ), ψ t ≤ q) ∧
    ∃ S : Finset (Tangent p ψ),
      ∀ t ∈ Set.Icc (1 + 2 * p.eta) (q - 2 * p.eta), ∃ l ∈ S, l.A * t + l.C = ψ t

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
