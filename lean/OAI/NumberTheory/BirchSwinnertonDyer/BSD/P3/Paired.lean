module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Complex

/-!
# Paired complexes API

Namespace `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired`. Generic preadditive category `C`; degrees `I` additive
commutative group with distinguished `1`.

* `Blocks` file: `Blocks (R : I → C)` degree+1 operators by four fields
  `a b c p` at **source** lane; `IsDiff` four equations; `Inter` diagonal intertwining.
  Taking explicit sums via `OAI.NumberTheory.BirchSwinnertonDyer.BSD.BinSum`, there are three ways to read the
  degree+1 operator as a matrix: `block` (left source lane `i`, no casts),
  `d` (degree `j`, choice of sums `Sums R`),
  `block'` (arbitrary lane indices with successor/equality proofs).
  Prove matrix identities first for `block`; pass to `block'` by substitution,
  then `d` by specialization; see `IsDiff` and `Inter` API.
* `Pair` file: bundle as preadditive category `Pair C I`; additive change of
  category `map`, `mapHom`, `mapFunctor`.
* `Complex` file: `Blocks.complex`, `Pair.complex`, additive `Pair.complexFunctor`
  take ordinary cochain complex using standard biproducts (`std`); explicit-choice
  cousins with apostrophe. `complexCompare` natural comparison for additive
  change of category.

Most constructed terms, lanes and choices are implicit-reducible (for
defeq of objects in typeclass search) but not reducible (to avoid unexpected
unfolding of projections); suggest this pattern also for explicit
`BinSum`s. Rewriting across defeq object expressions may need `erw`,
`change`, or `simpa ... using!`.
-/
