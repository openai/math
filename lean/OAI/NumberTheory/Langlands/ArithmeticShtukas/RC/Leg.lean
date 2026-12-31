module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.OldSeat.Unary
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Diagonal

/-! The two legs of the RC argument: old-active and wide-active.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open ArithmeticIntersections FundamentalCurve Arith Corner

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {m : T.unary.Model}
  {I : Type}

structure Visit (o : OldSeat m) (U : UFrame I) where
  /-- Active -/
  S : Arith
  /-- Trimmed -/
  R : Arith
  /-- Wide -/
  L : Arith
  [ns : S.NeutralTensor]
  [nr : R.NeutralTensor]
  advance : Map B.R.based S
  unbase : Map S R
  into : Map R L
  limit : ALim U (fun _ => B.R.based) into
  diag : Diagonal limit.pass (advance.seq unbase)
  strong : advance.Strong
  place : unbase.Strong
  equiv : place.neutral.IsEquiv
  ext : (R.nGenT.seq into.gT).External
  cofinal : S.nGenT.ArrowCofinal
  live : (o.base.advance strong).Live

attribute [instance] Visit.ns Visit.nr

class LegAPI : Prop where
  stay {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
      {m : T.unary.Model} (o : OldSeat m) (h : OldSat o.base) :
    B.R.based.nGenT.External ∧ (o.base.advance (Map.id_strong _)).Live
  visit {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
      {m : T.unary.Model} (o : OldSeat m) (h : OldSat o.base)
      {I : Type} (U : UFrame I) [U.CI] :
    Nonempty (Visit o U)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
