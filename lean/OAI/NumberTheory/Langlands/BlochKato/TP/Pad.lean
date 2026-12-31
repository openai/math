module

public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

/-!
# Axes and cost parameters for TP packets

There are arithmetic axes and, for each arithmetic axis, associated
marker (pencil) axes. We use finite stages with n arithmetic and n associated
markers each. In the infinite version each cost parameter varies only finitely
many axes from the tacit background.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

abbrev Axis : Type := ℕ ⊕ (ℕ × ℕ)
abbrev Axes (n : ℕ) : Type := Fin n ⊕ (Fin n × Fin n)

/-- Global cost variations; P is the type of arithmetic poles. -/
abbrev Cost (P : Type) [Zero P] :=
  (ℕ →₀ P) × ((ℕ × ℕ) →₀ (ℝ × ℝ))

/-- Cost on the n-th display. -/
abbrev Local (P : Type) (n : ℕ) :=
  (Fin n → P) × ((Fin n × Fin n) → ℝ × ℝ)

def restrict {P : Type} [Zero P] (n : ℕ) (c : Cost P) : Local P n :=
  (fun i => c.1 i, fun q => c.2 (q.1, q.2))

def Supported {P : Type} [Zero P] (n : ℕ) (c : Cost P) : Prop :=
  (∀ i, c.1 i ≠ 0 → i < n) ∧
  (∀ q : ℕ × ℕ, c.2 q ≠ 0 → q.1 < n ∧ q.2 < n)

end OAI.NumberTheory.Langlands.BlochKato.TP.Pad
