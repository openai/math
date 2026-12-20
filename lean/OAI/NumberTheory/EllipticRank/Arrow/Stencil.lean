module
public import OAI.NumberTheory.EllipticRank.Housing.Ready
public import OAI.NumberTheory.EllipticRank.Housing.Action

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Housing.Stencil
open OAI.NumberTheory.RankCircuits NSA

variable (e : ★(Env))
@[internal] abbrev Stocks : NSA.Obj.{1} := ★(Stock e.d)

variable (S : ★(Stock e.d))

@[internal] abbrev Tables : NSA.Obj.{0} := ★(S.Table)
@[internal] abbrev Scalars : NSA.Obj.{0} := ★(S.Scalar)

@[internal] abbrev Valid (a : ★(S.Table)) := ★(Gate S a)
@[internal] abbrev Admits (a : ★(S.Scalar)) := ★(Scalar S a)

@[internal] abbrev ReadyAt (tol : ℝˢ) (a : ★(S.Table)) := ★(Ready e S tol a)

@[internal] abbrev Identity : ★(S.Scalar) := ★(S.identity)
@[internal] abbrev Mul (a b : ★(S.Scalar)) : ★(S.Scalar) := ★(S.mul a b)
@[internal] abbrev Plus (a b : ★(S.Scalar)) : ★(S.Scalar) := ★(a+b)
@[internal] abbrev Sum (a b : ★(S.Table)) : ★(S.Table) := ★(a+b)
@[internal] abbrev Post (u : ★(S.Scalar)) (a : ★(S.Table)) : ★(S.Table) := ★(S.post u a)
@[internal] abbrev Pre (a : ★(S.Table)) (u : ★(S.Scalar)) : ★(S.Table) := ★(S.pre a u)

@[internal] abbrev Miss (a : ★(S.Table)) := ★(Missing e S a)
@[internal] abbrev Comm (a b c d : ★(S.Table)) := ★(Square e S a b c d)

end OAI.NumberTheory.EllipticRank.Housing.Stencil
