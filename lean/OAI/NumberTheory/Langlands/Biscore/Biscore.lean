module

public import OAI.NumberTheory.Langlands.Score.Score

/-!
# Opposite scored pair
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

/-- Opposite pair of scores, inducing a split measurement. -/
@[ext]
structure Biscore (L : Type*) [CompleteLattice L] [Ranked L] [CutOK L] where
  pos : Score L
  neg : Score L
  opp : pos + neg = 0

namespace Biscore

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] (P : Biscore L)

/-- A cut splits according to each measurement of P. -/
def Splits (x : L) : Prop :=
  ∀ t, x ⊓ P.pos.ge t ⊔ x ⊓ P.neg.gt (-t) = x

/-- A score respects the measurement P. -/
def Respects (F : Score L) : Prop :=
  ∀ t, P.Splits (F.ge t)

/-- The two pairs commute. -/
def Comm (Q : Biscore L) : Prop :=
  P.Respects Q.pos ∧ P.Respects Q.neg

end Biscore

end OAI.NumberTheory.Langlands
