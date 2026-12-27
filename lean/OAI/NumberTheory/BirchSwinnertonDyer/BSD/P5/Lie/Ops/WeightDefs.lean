module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Defs

/-!
# Weights on approximation rings

Adapter to use polynomial-budget weights before passing to cheap/tiny estimates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops

open Filter
open scoped Topology

variable {p : Nat.Primes}

/-- Additional laws making free finite modules over the real ring a cost category. -/
class Complete (O : Ops p) : Prop where
  cost_sep {a b : Type} [Finite a] [Finite b] (X : Matrix a b O.R) :
    (∀ t, O.cost X t = 0) → X = 0
  cost_tendsto {a b : Type} [Finite a] [Finite b] (X : Matrix a b O.R) :
    Tendsto (O.cost X) atTop (𝓝 0)
  cost_series {a b : Type} [Finite a] [Finite b] (X : ℕ → Matrix a b O.R) :
    (∀ n, O.cost (X (n+1) - X n) (-↑n) ≤ ENNReal.ofReal (Real.exp (-↑n))) →
    ∃ Y, ∀ t, Tendsto (fun n => O.cost (X n - Y) t) atTop (𝓝 0)

variable (O : Ops p) {I : Type*} {a b : I → Type} [∀ i, Finite (a i)] [∀ i, Finite (b i)]

/-- Weight ≤ w, using estimates of the Whole matrix. -/
def Weight (u w : I → ℝ) (X : ∀ i, Matrix (a i) (b i) O.R) : Prop :=
  ∃ P : Bound.Growth, ∀ i h, 1 ≤ h →
    O.cost (X i) (w i + P (|u i| + h)) ≤ ENNReal.ofReal (Real.exp (-h))

/-- Weight ≤ 0. -/
abbrev Tame (u : I → ℝ) (X : ∀ i, Matrix (a i) (b i) O.R) : Prop :=
  O.Weight u (fun _ => 0) X

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops
