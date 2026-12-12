module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix


@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence.Groups Matrix

/-- Tensor length, counting also `.one`. Otherwise as in release
`OAI.LinearAlgebra.Matrix.WidthCost`. -/
def cost : TensorExpr → ℕ
  | .x | .one => 1
  | .plus e f => max (cost e) (cost f)
  | .tens e f => cost e + cost f
  | .dual e => cost e

/-- Number of nodes. Used to say a word has standard size. -/
def stock : TensorExpr → ℕ
  | .x | .one => 1
  | .plus e f | .tens e f => stock e + stock f + 1
  | .dual e => stock e + 1

variable {n : Type} [DecidableEq n] [Fintype n]

/-- Weights on coordinates of a tensor expression.
From IteratedPeriods.ComparisonFamily, `wtEval`. -/
def wt (e : TensorExpr) (d : n → ℤ) : e.idx n → ℤ :=
  TensorExpr.rec (motive := fun f => f.idx n → ℤ)
    d (fun _ => 0)
    (fun _ _ p q => Sum.elim p q)
    (fun _ _ p q i => p i.1 + q i.2)
    (fun _ p i => -p i) e

variable {R : Type*} [AddCommGroup R]

/-- Kronecker sum. This additive-only version corresponds at modules of
Kähler differentials to the tensor connection form for iterated periods. -/
def cross {a b : Type} [DecidableEq a] [DecidableEq b]
    (u : Matrix a a R) (v : Matrix b b R) : Matrix (a × b) (a × b) R :=
  .of fun i j =>
    (if i.2 = j.2 then u i.1 j.1 else 0) +
    (if i.1 = j.1 then v i.2 j.2 else 0)

/-- Lie counterpart of `TensorExpr.eval`, for entries in
any abelian group (e.g., differential forms). -/
def lieAction (e : TensorExpr) (u : Matrix n n R) : Matrix (e.idx n) (e.idx n) R :=
  TensorExpr.rec (motive := fun f => Matrix (f.idx n) (f.idx n) R)
    u 0
    (fun _ _ v w => fromBlocks v 0 0 w)
    (fun _ _ v w => cross v w)
    (fun _ v => -vᵀ) e

end OAI.AlgebraicGeometry.ZilberPink.Period
