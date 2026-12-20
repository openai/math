module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Law
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Probe
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Defs
public import OAI.NumberTheory.BSD.RADCOM.KB

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Energy C11

variable {β : Beta}
variable {I R S : Type} [Fintype I] [DecidableEq I]
  [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

namespace Beta

def select (β : Beta) (f : R → S) : β.Subst R S :=
  Energy.Subst.ofLinear β
    { toFun := fun x i => x (f i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[simp] theorem select_act (β : Beta) (f : R → S) (x : S → ℝ) :
    (β.select f).act x = fun i => x (f i) := by
  rw [select, Energy.Subst.act_ofLinear]
  rfl

end Beta

namespace Energy.Form

def word (g : I → β.Form R) : β.Form (I × R) :=
  ∑ i, (β.select (Prod.mk i)).pull (g i)

end Energy.Form

variable {C : Sheet} [C.Tensor] {W : C.Ob}

namespace Energy.Euler

def word (I : Type) [Fintype I] [DecidableEq I] (e : β.Euler R) : β.Euler (I × R) :=
  ∑ i : I, (β.select (Prod.mk i)).euler e

def amp (e : β.Euler R) (I : Type) [Fintype I] [DecidableEq I]
    (A : (W.word I).Col) : β.Euler (I × R) :=
  (Nat.card A.I : ℝ) • e.word I

def correction (e : β.Euler (Fin 2)) : Corr PProbe where
  val {I} _ _ _ p := e.word I (β.sq (PProbe.xs p)) (β.sq (PProbe.xs p))

theorem correction_on (e : β.Euler (Fin 2)) [Nonempty I]
    (p : I → PProbe) (A : (W.word I).Col) :
    e.correction.on p A = e.amp I A (β.sq (PProbe.xs p)) (β.sq (PProbe.xs p)) := rfl

end Energy.Euler

namespace C11.Plane

variable (w : Plane β W) [C.Length] [C.Rectangle] [C.Linear KB]

structure Law : Prop where
  law : w.words.Law
  spectator : w.words.Spectator
  scalars : w.words.Scalars KB
  compatible : w.Compatible
  rk : W.rk = 1
  total : w.words.ZeroTotal

variable [C.Complete]

structure WithEI (e : β.Euler (Fin 2)) : Prop extends w.Law where
  ei {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (q : I → UQuat) (A : (W.word I).Col) :
    ((w.phase q).lat A).EI (e.amp I A)

structure WithGood (e : β.Euler (Fin 2)) : Prop extends w.Law where
  ei {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (q : I → UQuat) (A : (W.word I).Col) :
    ((w.phase q).lat A).EIGood (e.amp I A)

structure Valid : Prop extends w.Law where
  nonpos : w.words.Nonpos
  ei {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (q : I → UQuat) (A : (W.word I).Col) :
    ((w.phase q).lat A).EIGood 0

end C11.Plane
end OAI.NumberTheory.BSD.RADCOM
