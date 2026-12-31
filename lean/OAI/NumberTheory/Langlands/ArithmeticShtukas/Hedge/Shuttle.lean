module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductTower
public import OAI.NumberTheory.Langlands.WireSys.OpBasic

/-!
# Shuttle — reversing product motion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge

open scoped Ac

open ArithmeticIntersections Arith FundamentalCurve WireSys

variable {B E : Base} [B.R.NeutralTensor] [E.R.NeutralTensor]
  {T : Tower B} {U : Tower E} {F : TFun B.R.N.op E.R.N}

/-- Conditions for reversal. -/
structure Shuttle (sync : T.Z → U.Z) (e : T.unary.op.Emb (U.unary.pull F)) : Prop where
  full (X Y : B.R.N.op) : Function.Surjective (F.map : Mor X Y → _)
  ess (Y : E.R.N) : ∃ X, Nonempty (IsoA (F X) Y)
  clock (z) : (sync z).1 = z.1
  surj : e.Surjective
  moves (z) {X} (p : T.unary.op.pred X) :
    e ((T.D.action.act z).op p) = ((U.D.action.act (sync z)).pull F) (e p)

namespace Shuttle

variable (sync : T.Z → U.Z) (e : T.unary.op.Emb (U.unary.pull F))

structure Match {J : Type} [Finite J] (q : (T.prod J).op.Emb ((U.prod J).pull F)) : Prop where
  surj : q.Surjective
  axis (j) {X} (p : T.unary.op.pred X) :
    q ((T.axis j).op p) = ((U.axis j).pull F) (e p)
  moves (z) {X} (p : (T.prod J).op.pred X) :
    q ((T.act z).op p) = ((U.act (sync ∘ z)).pull F) (q p)

def Extends : Prop :=
  ∀ (J : Type) [Finite J], ∃! q : (T.prod J).op.Emb ((U.prod J).pull F), Match sync e q

end Shuttle
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge
