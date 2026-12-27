module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start.Trace

/-! # Visibility at level K away from p -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start

open Auto B

/-- If a trace polynomial acts by zero on vectors at this tame level,
it vanishes at the given lift. -/
def Visible {p : Nat.Primes} (X : Start p) (K : Level) (ρ : GRep Gℚ ℤ_[p]) : Prop :=
  ∀ P : Expr p Gℚ, P.eval ρ.tr ≠ 0 →
    ∃ x : X.H, (∀ q ≠ p, FixedAt q (K q) x) ∧ P.op X.t x ≠ 0

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Start
