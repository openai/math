module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Axis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.World


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P3

/-- Index into the deterministic refinement (`z` = reserved axis,
`c` = coefficient prime, `p` = phase prime). -/
structure Refinement (R : P2.Realization) (z : ℝ) (c p : Nat.Primes) : Type

end BSD.P3

namespace BSD.P2.Realization

/-- Refinement reserving the `z`-axis, coefficients powers of `c`,
poles refined at `p`. -/
abbrev refining (R : Realization) (z : ℝ) (c p : Nat.Primes) :
    P3.Refinement R z c p := ⟨⟩

/-- Refinement reserving the zero axis, coefficients powers of `p`,
poles refined also at `p`. -/
abbrev refine (R : Realization) (p : Nat.Primes) :
    P3.Refinement R 0 p p := R.refining 0 p p

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
