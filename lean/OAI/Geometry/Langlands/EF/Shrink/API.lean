module

public import OAI.Geometry.Langlands.EF.Shrink.Output
public import OAI.Geometry.Langlands.EF.XorCore
public import OAI.Geometry.Langlands.EF.Precision
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# EF Shrink: block theorem

Used in the Euclidean-flat argument for Paper 1.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink

open Filter

/-- Planner performs the Shrink approximation at scale `s`.

Volume reduction into a combination of page tensors with link budget at most
`2^(-m) * e`, uniformly in free pins and initial exponent. -/
def At (s : Scale) (c m : ℕ) : Prop :=
  ∀ (α : Type) [Bits α], width α ≤ s.e * s.t^20 / s.H →
    ∃ l : Page.Layout s α,
      ∀ N : (s.Lane → α) → ℤ, XV (s.e * s.t^20 / s.H) N →
        ∃ o : Output s,
          o.Good l.count (s.e / 2^m) ((c + 3) * s.e) ∧
            ∀ (j₀ : s.Cost) x, Noise ((c * s.e : ℕ) : ℤ)
              (2^s.exp j₀ * (N x : ℚ) - o.eval j₀ (Page.Layout.pins l x))

/-- Shrink assertion with the choice of scale constant. -/
def Theorem : Prop :=
  ∃ L : ℕ, 100 ≤ L ∧ ∀ c m, ∀ᶠ n in atTop, At ⟨L, n⟩ c m

end OAI.Geometry.Langlands.EF.Shrink
