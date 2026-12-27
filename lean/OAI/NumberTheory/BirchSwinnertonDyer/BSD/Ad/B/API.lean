module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Cloud.Geometry

/-!
# Cloud algebra API

Classical. Use
```
open OAI.NumberTheory.BirchSwinnertonDyer.BSD OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2 OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT

variable {A B : Slot} [Live A] [Live B] {e : Env}
```

**Slots.** Slot = H.Row.Shape ℕ, family of finite types. Plus and
times by direct Sum and Prod. [Live] means nonempty at every index.
See OAI/NumberTheory/BirchSwinnertonDyer/BSD/Slots.lean. For the matrices and blocks, see
`OAI/NumberTheory/BirchSwinnertonDyer/BSD/H/Row/Matrices.lean` and
`OAI/NumberTheory/BirchSwinnertonDyer/BSD/H/Row/Mat/Blocks.lean`. Opens above.
`Op A B` is `Mat A B ℂ`, family of matrices, from B to A.
Operators compose with `f ◆ g`, tensor `f ⍟ g`, block `f.bidi g`.
`f.adj`, `f.tr`, etc. `Reindex A B` family of equivalences; helpers
(swap, assoc, unitL/R) in
`OAI/NumberTheory/BirchSwinnertonDyer/BSD/H/Row/Matrices.lean`.
`BasisChange A B` invertible Op: mat/inv, refl, mul, symm, adj,
perm, kron, bidi, shear; unitary predicate.
No hidden coefficient rings/typeclasses. Use exact matrices,
not germs; coherence expressed by permutation.

**Environment.** `Env` containing numerical place (ultrafilter
`e.u` on ℕ, `e.lam` tends to zero through positive numbers); cloud
column layers, generator axioms (OAI/NumberTheory/BirchSwinnertonDyer/BSD/Ad/Env.lean). Constructed in the volume
theory from thermal price.

**Cloud e A.** (OAI/NumberTheory/BirchSwinnertonDyer/BSD/Ad/Cloud.lean; also definitions of core operations.)
One complete tight lattice space per live slot. Type 1.
Lattice, Shifted mass 1, CAT0, zero origin. For facts import
`OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Disp` (not re-exported here). Shift `shift t x`,
`vol x`, `gap x y = vol (x ⊔ y) - vol y` (charge x on top of y).
`mix t x y` segment point fraction t.

**Peers.** (Gauges, Elementary.) `e.Peers A B` means dimensions
`A.dim` and `B.dim` comparable along ultrafilter with positive
limiting `e.ratio A B` (dimension A / B). Required for additive
operations among slots. For nonlive slots also lower-level APIs.

**Costs.** (Cost, Elementary.) `e.Cost f s` means scaled log operator
norm asymptotically ≤ s; `e.Tame f` means some s.
`e.budget s i` = exp(s/lam), `coin` complex scalar. `e.lift A s`
corresponding scalar BasisChange.

**Linear relational calculus.** Laws, Carries, Algebra.
* `e.Admits f` on Ops, includes `e.Peers`. All tame f between peers
  admitted. Also certain unbounded operators (e.g. invertible-diagonal with
  bounded second moments of scaled log absolute values; see Climbing).
* `X.Carry f Y` (includes Admits). Closed under finite sums,
  composition, tensoring, block sums, negation, etc. With carry goals
  one can just compose without any extra hypotheses.
* Universal operations when admitted:
  `X.extend f Y` (think Y + fX), `X.cut f Y` (cut X by Y).
  Usual universal properties, lattice hom for joins/meets as
  appropriate.
* `e.Ready u` means both u and inverse admitted. Then have
  `act u X`, isometry and lattice iso, vol shifted by `e.drift u`.
  `perm`ute slots always.
* `X.Matches u Y` means carry by u both ways: succinctly proves
  readiness and equation `act u X = Y`, through carry goals.
* `X.sum Y` (Peers), direct sum, characterized by carry of injections
  and projections.
* `X.ten Y` tensor, any slots. Separately lattice hom,
  exact (preserves cuts/extensions tensoring by fixed third point),
  vol additive. Coherence up to acting by `perm`.
* `X.amp I` arbitrary-slot amplification just `X.ten 0`. Mixer lemma
  `Carry.mix` (cost of mixing copies).
* All ops totalized (e.g. `extend` requires no proof Admits to type;
  only lemmas about it require that).

**Quantitative calculus.** Leak, Geometry.
* `X.leak f Y` measured per TARGET slot; `leak_cut` identity.
  Subadditive in f. Composition triangle. Gap-lipschitz.
* The listed algebraic operations on lattices continuous for metric and gap (when
  applicable, e.g. fixed ready GL). Carry closed, preserved along segments.
* `act` commutes with geodesic interpolation. So does `sum`.
  Tensor is isometric separately, hence commutes with interpolation
  separately.

**Separately imported:**
* Climbing: diagonal operators Ready via empirical spectrum.
  LowRank: rank bounds. Positive: positive families.
* Convolution theorem and tensor distance formula
  (`OAI/NumberTheory/BirchSwinnertonDyer/BSD/Ad/Convolution.lean`).
* Thermal caps, wire API etc.

**Raw program calculus:** `ofProg` maps program to cloud point,
correct when `Program.Admitted`. Geometry above may be used
without it (except for constructing the points).
-/
