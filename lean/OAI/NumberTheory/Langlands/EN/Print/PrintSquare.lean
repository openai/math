module

public import OAI.NumberTheory.Langlands.EN.Print
public import OAI.NumberTheory.Langlands.GridPrint

/-!
# Equal tensor powers

We require a specified binary power law for the half times. This
identifies registers by integral isomorphisms as symmetric monoidal
functors, not just per label. Iterating gives binary trees.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN.Print

open ArithmeticIntersections.Selection

variable {K : LabelKit} {C : Ac} [Tensor C] [Rows C]
    {G : Geo K} {S : LMS C} {F : PosReal → SGFun K.groupoid (Row.core C)}

def Squares (P : ∀ t, Print G S (F t) t)
    (iso : ∀ t : Time, SGBin (F t.half) (F t.half) (F t)) : Prop :=
  ∀ (t : Time) {A} (x : State G A),
    S.act ((iso t).iso A) (S.mul (P t.half x) (P t.half x)) = P t x

end OAI.NumberTheory.Langlands.EN.Print
