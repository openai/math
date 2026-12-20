module
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Maps
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Presentation
public import OAI.NumberTheory.BSD.RADCOM.C09.Chart.Shapes
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Plus
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Cols

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Op

open AG Sheet

variable {k : Type} [Field k] {X : Space k}
variable {C : Sheet} [C.Linear k] {S : Shell C} {W : C.Ob} (P : Op W X)

section Actors

variable (c : Chart S ℝ) (F : S.F)

/-- Every actor is rational in F. -/
def Rational : Prop := ∀ a, c.Rational F F (P.act a).arr

/-- Every actor is integral in F. -/
def Integral : Prop := ∀ a, c.Integral F F (P.act a).arr

theorem Integral.rational {P : Op W X} {c : Chart S ℝ} {F : S.F} (h : P.Integral c F) :
    P.Rational c F := fun a => (h a).toRational

end Actors

variable [C.Ab]

section Frames

variable (q : S.Shapes) (F : S.F)
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Frame from a model: restrict from trivial columns along
the evaluation of j. -/
def objModel (s : C.Stack ι) (j : Matrix κ ι X.Fn) (e : Matrix ι ι P.aff.Fn) : S.F :=
  let t := W.colsStack κ
  q.domain (q.amp F t) (P.arr s t e 1 j)

theorem eta_objModel (h : q.Strict) (s : C.Stack ι) (j : Matrix κ ι X.Fn)
    (e : Matrix ι ι P.aff.Fn) :
    S.η (P.objModel q F s j e) = s.total :=
  h.domain _ _

variable [DecidableEq ι]

/-- Frame via any presentation. -/
def objWith (s : C.Stack ι) (D : Presentation X ι) (e : Matrix ι ι P.aff.Fn) : S.F :=
  let t := W.colsStack D.m
  let e' := P.frame D.U
  q.range (P.objModel q F t D.j e') (P.arr t s e' e D.p)

theorem eta_objWith (h : q.Strict) (s : C.Stack ι) (D : Presentation X ι)
    (e : Matrix ι ι P.aff.Fn) :
    S.η (P.objWith q F s D e) = s.total :=
  h.range _ _

/-- Frame by evaluating bundle V. The parts of s should all be W,
and e should be a frame. -/
def obj (s : C.Stack ι) (V : Bundle X ι) (e : Matrix ι ι P.aff.Fn) : S.F :=
  P.objWith q F s (.core V) e

/-- Frame by evaluating line L. Use with `P.LFrame L s`. -/
def objL (L : Line X) (s : P.aff.Fn) : S.F :=
  P.obj q F (.single W) L.bundle (Matrix.of fun _ _ => s)

end Frames

section

variable (c : Chart S ℝ) (q : S.Shapes) (F : S.F)

/-- Family evaluation has good reduction: exact in the base frame
(trivial line evaluating there). -/
structure Good : Prop where
  presentable : Presentable X
  law : c.Law
  full : c.Full q
  strict : q.Strict
  ok : S.Ok F
  eta : S.η F = W
  isom_zero : c.Isom F (P.objL q F 0 1) W.id
  integral {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {s : C.Stack ι} {t : C.Stack κ}
    {U : Bundle X ι} {V : Bundle X κ} {e e'} {f : Matrix κ ι X.Fn} :
    (∀ i, s.part i = W) → (∀ j, t.part j = W) →
    P.Frame U e → P.Frame V e' → f ∈ U.hom V →
    c.Integral (P.obj q F s U e) (P.obj q F t V e') (P.arr s t e e' f)
  tight {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {s : C.Stack ι} {t : C.Stack κ}
    {U : Bundle X ι} {V : Bundle X κ} {e e'} {f : Matrix κ ι X.Fn} :
    (∀ i, s.part i = W) → (∀ j, t.part j = W) →
    P.Frame U e → P.Frame V e' → f ∈ U.hom V →
    ((∃ g : Matrix ι κ X.Fn, g * f = 1) ∨ (∃ g : Matrix ι κ X.Fn, f * g = 1)) →
    c.Tight (P.obj q F s U e) (P.obj q F t V e') (P.arr s t e e' f)

end

section
variable {P : Op W X} {q : S.Shapes} {F : S.F}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {s : C.Stack ι} {V : Bundle X ι} {e : Matrix ι ι P.aff.Fn}
variable {L : Line X} {t : P.aff.Fn}

theorem eta_obj (h : q.Strict) : S.η (P.obj q F s V e) = s.total :=
  P.eta_objWith _ _ h ..

theorem eta_objL (h : q.Strict) : S.η (P.objL q F L t) = W :=
  eta_obj h

variable {c : Chart S ℝ} (h : P.Good c q F)
include h

theorem Good.eta_obj : S.η (P.obj q F s V e) = s.total :=
  Op.eta_obj h.strict

theorem Good.eta_objL : S.η (P.objL q F L t) = W :=
  Op.eta_objL h.strict

theorem Good.ok_obj (hs : ∀ i, s.part i = W) (he : P.Frame V e) :
    S.Ok (P.obj q F s V e) :=
  (h.integral hs hs he he V.one_mem).ok_src

theorem Good.ok_objL (ht : P.LFrame L t) :
    S.Ok (P.objL q F L t) :=
  h.ok_obj (fun _ => rfl) ht.bundle

end

end OAI.NumberTheory.BSD.RADCOM.C11.Op
