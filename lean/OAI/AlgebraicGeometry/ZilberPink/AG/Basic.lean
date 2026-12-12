module

public import OAI.AlgebraicGeometry.ZilberPink.AG.Dimension
public import OAI.AlgebraicGeometry.ZilberPink.AG.ZProd
public import OAI.AlgebraicGeometry.ZilberPink.AG.Pi
public import OAI.AlgebraicGeometry.ZilberPink.AG.Scalar
public import OAI.AlgebraicGeometry.ZilberPink.AG.Connectivity

/-!
# Basic algebraic geometry API

See `OAI.AlgebraicGeometry.ZilberPink.AG` for definitions and conventions. This module collects
the basic API (irreducible components, dimension basics and product/subtype/affine
space instances). Within the `OAI.AlgebraicGeometry.ZilberPink.AG` namespace:

* `Morph`: `Morph f` API (`hf.arrow`, `hf.arrow_points`, `hf.hom_supp`, `hf.regAt`,
  `hf.continuous`, `hf.zcontinuous`); `pointsHomeo`.
* `ZBasic`: `ZC`, `ZO`, `ZLC`, `ZI`, `ZK`, `zcl` API; `supp` for underlying scheme point.
* `Support`: `sch s` transports constructible sets to the underlying scheme;
  `schClosure s` is the Zariski closure there. Chevalley (`ZK.image`).
* `Components`: `Comp s t` irreducible component t of s, `components s` Finset.
  These work for **any** s. `ZI.exists_comp`, `Comp.inter_zcl`, `Comp.zcl`,
  `comp_zcl_iff`, `Comp.exists_open`, `comp_inter_iff`, `ZI.zcl_inter`, `ZI.subset_iUnion`.
* `Imm`: predicate `MorphWith P f` (morphism whose arrow has property `P`).
  `Imm f`, `ClosedImm f`, `OpenImm f`.
* `ImmZ`: `Imm.morph_of_comp` and `Imm.zlc_range` etc.
* `Subtype`: given `[Fact (ZLC s)]`, `↥s` has induced `Var` structure; `imm_val`, `morph_val`.
* `Dimension`: `dimZ_mono`, `dimZ_union`, `dimZ_components`, `exists_comp_dimZ`,
  `dimZ_eq_zero` (iff finite), `ZI.zcl_eq_zcl_of_dimZ`, `ZI.eq_of_dimZ` (irred.
  sets can't have nonempty proper closed subsets of the same dimension),
  `dimZ_image_le`, `Imm.dimZ_image`, `ZI.eta` (scheme generic point).
* `Connectivity`: `ZK.closure_eq` (euclidean closure = Zariski),
  `zc_connectedComponent`, `zo_connectedComponent`.
* `QMorph`: `qconj`, `Defined`, `QMorph`, `QMorph.morph`.
* `Transport`: transporting variety structure along an analytic isomorphism
  (plots both ways); `VarData`.
* `Prod`, `Pi`: product instances (`[Finite ι]` for Pi).
* `ZProd`: `ZI.prod`, `comp_prod_iff`, `Imm.prodMap`, `zc_eq` (equalizer closed).
* `Line`: ℂ instances; `Morph.section`, `valΓ` (evaluation at point), `morph_iff_valΓ`,
  `qconj_complex`.
* `Scalar`: scalar arithmetic, `Morph.add`, `Morph.inv`, `Morph.aeval`, ...

`fun_prop` proves many `Morph` and some `QMorph` goals.
For purely Zariski topology lemmas one may use `attribute [local instance high] zar`.
Beware subtype: `zar ↥s` is *not definitionally* the induced topology; they are equal
by `imm_val.zIsEmbedding`. Products likewise aren't definitionally product topology
(and not even equal). Outside of purely Zariski work stick to default (analytic)
instances.

-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.AG

open CategoryTheory _root_.AlgebraicGeometry Topology Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

end OAI.AlgebraicGeometry.ZilberPink.AG
