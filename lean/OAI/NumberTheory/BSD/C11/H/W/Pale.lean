module

public import OAI.NumberTheory.BSD.C11.H.W.QNeutral
public import OAI.NumberTheory.BSD.C11.Script.Defs
public import OAI.NumberTheory.BSD.C11.B.Dye
public import OAI.NumberTheory.BSD.C05.Energy.EI

/-!
# Pale columns

The centered script in W satisfies the Pale condition: the degrees are
neutral, closed and satisfy the zero-Euler inequality on every sheet of
every word; the word volumes are one.
-/

@[expose] public section

namespace OAI.NumberTheory.BSD

open ShaFiniteness ShaFiniteness.Stage

variable {C : Stage} [C.Full] {X : C.Obj} {ι : Type}

structure QColumn.Pale [Fintype ι] (D : QColumn ι X) (β : Set.Ioc (0:ℝ) 1) : Prop where
  neutral : D.Neutral
  closed : D.Closed
  ei (s : Sheet X) : ((D.d s).real β).EI 0
  vol : X.vol = 1

namespace C11.Script

variable [C.Tensor]

def Pale (S : Script X ι) (β : Set.Ioc (0:ℝ) 1) : Prop :=
  ∀ w, (S.col w).Pale β

variable {S : Script X ι} {β : Set.Ioc (0:ℝ) 1}

lemma Pale.group (h : S.Pale β) (w : Word X ι) : (S.group w).Pale β :=
  fun v => h (w.bind v)

variable [Fintype ι] [DecidableEq ι]

lemma Pale.base (h : S.Pale β) : S.base.Pale β :=
  h (.one ..)

lemma Pale.vol (h : S.Pale β) : X.vol = 1 :=
  h.base.vol

end C11.Script
end OAI.NumberTheory.BSD
