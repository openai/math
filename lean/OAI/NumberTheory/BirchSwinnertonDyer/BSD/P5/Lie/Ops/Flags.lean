module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops.Show

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops

open Filter
open scoped ENNReal

variable {p : Nat.Primes}
variable {x y : Type} [Fintype x] [Fintype y]

@[expose] public section

section

variable {O : Ops p}
variable {E : Matrix x x O.A} {cp : Matrix y x O.F} {cr : Matrix y x O.R}

structure Show.Support {k d h n : ℕ} (T : O.Show E cp cr k d h n)
    (s w : Subalgebra ℚ O.A) (u : Subalgebra ℚ O.F) : Prop where
  X (i) : Entries s (T.X i)
  f (i) : T.f i ∈ w
  L (i) : T.L i ∈ u

end

variable (O : Ops p) (E : Matrix x x O.A) (cp : Matrix y x O.F) (cr : Matrix y x O.R)

/-- Trial criterion for one auxiliary support. -/
def Score (s w : Subalgebra ℚ O.A) (u : Subalgebra ℚ O.F) : Prop :=
  ∃ k d h : ℕ, 0 < h ∧ ∀ᶠ n in atTop,
    ∃ T : O.Show E cp cr k d h n, T.Support s w u

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Ops
