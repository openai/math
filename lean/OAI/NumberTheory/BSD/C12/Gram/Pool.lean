module

public import OAI.NumberTheory.BSD.C12.Gram.Spec
public import OAI.NumberTheory.BSD.C12.BLex.BoxDefs
public import OAI.NumberTheory.BSD.Cat.Neutral.Closure
public import OAI.NumberTheory.BSD.AG.FMat.Gram

/-!
# Gram calculus for a pool of divided E lines

`Lines` specifies degrees on singletons and pairs by vector data.
Then (`[PoolAPI]`) on a product for any finite set of these lines:

* the score functional on the block is specified by the vector
  Gram matrix;
* if each vector occurs on arbitrarily fresh axes, values on valid
  widths are semistable.

All on scopes satisfying the domain predicate; axis-indexed
families may carry irrelevant entries off this domain.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.BLex

open RankCircuits.EC (Geo)
open scoped InnerProductSpace

variable {E : Geo} {A : AC} [A.Tensor]

/-- Product on a finite scope. -/
abbrev pool (k : A.KLin Kalg) (F : ∀ i, BLex (widthChart E {i}) A) (s : Scope) :=
  boxes (s := fun i : s => {i.val}) k s (fun i : s => F i.val)

variable {V : Type} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (k : A.KLin Kalg) (P : Axis → Prop)
variable (F : ∀ i, BLex (widthChart E {i}) A) (v : Axis → V)

structure Lines (k : A.KLin Kalg) (P : Axis → Prop)
    (F : ∀ i, BLex (widthChart E {i}) A) (v : Axis → V) : Prop where
  domain : ∀ i, P i → i.div = true ∧ i.color = .E
  line : ∀ i, P i → (F i).IsLine k
  self : ∀ i, P i → (F i).pair i.row i.row = ⟪v i, v i⟫_ℝ
  pair : ∀ i j, P i → P j → i ≠ j →
    ((F i).box ({i} ∪ {j}) (F j)).pair i.row j.row = ⟪v i, v j⟫_ℝ

structure Lines.Product (k : A.KLin Kalg) (P : Axis → Prop)
    (F : ∀ i, BLex (widthChart E {i}) A) (v : Axis → V) (s : Scope) : Prop where
  line : (pool k F s).IsLine k
  row : ∀ i ∈ s, ∀ j ∈ s,
    (pool k F s).pair i.row j.row = ⟪v i, v j⟫_ℝ
  semi : (∀ i, P i → ∀ t : Scope, ∃ j ∉ t, P j ∧ v j = v i) →
    ∀ W, GoodWidthIn s W → ((pool k F s).eval W).Semistable (gram v W)

class PoolAPI : Prop where
  product {E : Geo} {A : AC} [A.Tensor] [A.Ntensor]
    {V : Type} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    {k : A.KLin Kalg} {P : Axis → Prop}
    {F : ∀ i, BLex (widthChart E {i}) A} {v : Axis → V}
    (h : Lines k P F v) {s : Scope} (hs : ∀ i ∈ s, P i) :
    Lines.Product k P F v s

omit [A.Tensor] in
/-- Real Gram formula from row coefficients on E axes. -/
theorem score_eq_gram (v : Axis → V)
    {s : Scope} {H : BLex (widthChart E s) A}
    (hc : ∀ i ∈ s, i.color = .E)
    (hr : ∀ i ∈ s, ∀ j ∈ s, H.pair i.row j.row = ⟪v i, v j⟫_ℝ)
    {W : Width} (hw : W.In s) :
    H.score W = gram v W := by
  rw [H.score_sum_real hc, gram_eq_sum _ hw]
  exact Finset.sum_congr rfl fun i hi =>
    Finset.sum_congr rfl fun j hj => congrArg _ (hr i hi j hj)

namespace Lines

export PoolAPI (product)

variable {k P F v} [A.Ntensor] [PoolAPI] (h : Lines k P F v)
variable {s : Scope} (hs : ∀ i ∈ s, P i)
include h hs

theorem boxes : (pool k F s).IsLine k :=
  (h.product hs).line

theorem row {i j} (hi : i ∈ s) (hj : j ∈ s) :
    (pool k F s).pair i.row j.row = ⟪v i, v j⟫_ℝ :=
  (h.product hs).row i hi j hj

theorem score {W : Width} (hw : W.In s) :
    (pool k F s).score W = gram v W :=
  score_eq_gram v (fun i hi => (h.domain i (hs i hi)).2) (h.product hs).row hw

theorem semi (fresh : ∀ i, P i → ∀ t : Scope, ∃ j ∉ t, P j ∧ v j = v i)
    {W} (hw : GoodWidthIn s W) :
    ((pool k F s).eval W).Semistable (gram v W) :=
  (h.product hs).semi fresh W hw

end Lines
end OAI.NumberTheory.BSD.BLex
