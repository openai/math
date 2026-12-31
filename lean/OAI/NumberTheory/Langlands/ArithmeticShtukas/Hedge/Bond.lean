module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.System
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
public import OAI.NumberTheory.Langlands.ReversalNeutral
public import OAI.NumberTheory.Langlands.BaseDual
public import OAI.NumberTheory.Langlands.Base.Coherent

/-!
# Turning to emitter orientation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge

open ArithmeticIntersections Arith FundamentalCurve

variable {B E : Base}

abbrev Back (T : Tower B) (E : Base) :=
  (q : LieQuotient T.K) → PrimeMotion E.P q.G

abbrev turn (T : Tower B) (ξ : Back T E) : Tower E where
  K := T.K
  motion := ξ

section
variable {R S : Arith} [R.NeutralTensor] [S.NeutralTensor]
variable {G : Type} [Group G]

def starCut (r : Reversal R S) {X : R.N} (p : R.wires.pred X) :
    S.wires.pred (r.nAnti.f X) :=
  r.cut (P := (R.ofN X).gen) p

structure Aligns (r : Reversal R S)
    (D : R.wires.SubRightAct G) (D' : S.wires.SubRightAct G) : Prop where
  mem {X : R.N} (p : R.wires.pred X) :
    D'.sub.mem (starCut r p) ↔ D.sub.mem p
  eval (g : G) {X : R.N} (p : R.wires.pred X) (h : D.sub.mem p) :
    D'.eval g (starCut r p) = starCut r (D.eval g p)

def Aligned (r : Reversal R S)
    (D : R.wires.SubRightAct G) (D' : S.wires.SubRightAct G) : Prop :=
  Aligns r D D' ∧ Aligns r.symm D' D

end

variable [B.Valid] [E.Valid]

structure Bond (r : Reversal B.R E.R) (T : Tower B) (ξ : Back T E) : Prop where
  dual : B.Dual E r
  valid : (turn T ξ).Valid
  full : Aligned r T.D (turn T ξ).D
  lie (q : LieQuotient T.K) : Aligned r (T.motion q).D (ξ q).D

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge
