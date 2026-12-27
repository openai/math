module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Defs

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Tile.Feed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Det.Relation
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Round.Finite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Round.Cusp

/-!
The modularity criterion via short symbols.

`criterion` recovers a weight-two cusp form from a sequence of torsion
eigensymbols. The key hypothesis is a linear depth bound. On the symbol
of order `p^(r+1)`, the difference operator `g − 1` for each g at the
fixed p-level kills the symbol after at most C(r+1) applications.
This lets [`Tile.feed`](Tile/Feed.lean) interpolate the weights in the
crossing sum by polynomials of degree O(r). The sum then gives p-adic
approximations to the series by quasimodular forms of weight filtration O(r).

A determinant estimate turns these approximations into an exact
[polynomial dependence](Det/Relation.lean). Lowering and weight
derivations give a homogeneous relation with modular coefficients,
hence a [finite orbit](Round/Finite.lean) for some rational weight.
The Hecke relations force weight two and congruence modularity.
[`Round.cusp`](Round/Cusp.lean) completes the argument.

The strategy draws on prior Lean work in `OAI.NumberTheory.RankCircuits.XL`,
especially the modules `Classic.Dream`, `Classic.Resultant`, `Classic.Signal`,
`Classic.Reverie`, `Classic.Growth`, `Auto.SymH` and `Iw.Wind`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

open Auto

theorem criterion (p : Nat.Primes) (hp : Odd p.val) (K : Level) (S U : Finset Nat.Primes)
    (hpS : p ∈ S) (a : ℕ → ℤ) (ha : Eigen S U a)
    (C : ℕ) (short : ∀ r : ℕ, ∃ x : Raw (PMod p),
      p.val^r • x ≠ 0 ∧ p.val^(r+1) • x = 0 ∧ Short p K S U a (C * (r+1)) x) :
    ∃ N : ℕ, 0 < N ∧ ∃ f, IsCuspForm (Gamma0 N) 2 f ∧ QSeries 1 f (fun n => a n) := by
    obtain ⟨N,hN,D,approx⟩ := Tile.feed p hp K S U hpS a ha C short
    obtain ⟨k,M,cyc⟩ := Round.finite ha (Det.relation ha hN approx)
    exact ⟨M,cyc.pos,f a,Round.cusp ha cyc,ha.series⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi
