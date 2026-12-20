module
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Ribbon
public import OAI.NumberTheory.BSD.RADCOM.C11.Fam.WordOps
public import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Sec
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Law
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Matrix.Defs
public import OAI.NumberTheory.BSD.RADCOM.C11.Moment.GroupCols
public import OAI.NumberTheory.BSD.RADCOM.EC.C11.Incidence

/-!
# Evaluating incidence ribbons

At a single realization (no selector pasting). Applies at stages and
also separately per grade in the limit.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet C11 C11EC

variable {C : Sheet}


variable [C.Linear KB] {W : C.Ob} {I : Type} [Fintype I]

namespace C11EC.Stack

variable {w : I → ℤ} (s : Stack w) (P : GaugeOp W I)

/-- Assembled section cut after twisting. -/
def sec (T : Matrix I I ℤ) : C.Cut :=
  (W.groupCols (fun i => (s.S i : Type))).box
    (fun i => P.sec (s.a i) w (s.twist T i) (s.deg T i) (s.S i))

end C11EC.Stack

namespace C11.Moment

variable [DecidableEq Γ] [C.Ab]

structure EvalHyp (P : GaugeOp W I) (d : Chart W.columnShell ℝ) : Prop where
  law : d.Law
  columns : d.Columns
  scalars : d.Scalars KB
  good : P.Good d.free d.famShapes W.familyBase
  rat : P.Rational d.free W.familyBase
  gauged : P.Gauged d.free d.famShapes W.familyBase

namespace Ribbon

variable {A : Matrix I (Fin 2) ℤ} {p q : Bool → BVec}
  {c : Incidence A p q} {B : BMat} {T : Matrix I I ℤ}

structure Outer {F : Type 1} (R : Ribbon C F)
    (_r : Realization c B T) (P : GaugeOp W I) : Prop where
  cutP (i) : (R.a i).im = (c.pos i).sec P T
  cutN (j) : (R.b j).ker = (c.neg j).sec P T
  coeff (i j) : R.c i j = W.mtrx (c.coeff i j)

structure Raw (R : Ribbon C W.Col) (r : Realization c B T) (P : GaugeOp W I)
    (reg : W.Col → C.Cut → Prop) : Prop extends R.Outer r P where
  P_eq (i) : R.P i = W.colsCol (c.pos i).ambient
  N_eq (j) : R.N j = W.colsCol (c.neg j).ambient
  Y_eq : R.Y = W.colsCol (middle B)
  exact (d : Chart W.columnShell ℝ) (hd : d.Reg = reg)
    (h : EvalHyp P d) (hi : P.Integral d.free W.familyBase) : R.Exact d

structure Eval (R : Ribbon C W.columnShell.Free) (r : Realization c B T)
    (P : GaugeOp W I) (reg : W.Col → C.Cut → Prop) : Prop extends R.Outer r P where
  P_eq (i) : R.P i = W.columnShell.embed (W.colsCol (c.pos i).ambient)
  N_eq (j) : R.N j = W.columnShell.embed (W.colsCol (c.neg j).ambient)
  Y_eq : R.Y = P.obj (W.columnShell.freeShapes reg) W.familyBase
    (W.colsStack (middle B)) r.H (P.frame r.H)
  S_obj (i) : (R.S i).obj = W.cols ((c.pos i).src T)
  Q_obj (j) : (R.Q j).obj = W.cols ((c.neg j).target B (q j))
  exact (d : Chart W.columnShell ℝ) (hd : d.Reg = reg) (h : EvalHyp P d) : R.Exact d.free
  comm (e : W.End) (hc : P.Comm e) :
    let Y := (e.cols (middle B)).arr
    (∀ i, let S := (e.cols ((c.pos i).src T)).arr
          R.a i ⊚ S = (e.cols (c.pos i).ambient).arr ⊚ R.a i ∧ R.f i ⊚ S = Y ⊚ R.f i) ∧
    (∀ j, let Q := (e.cols ((c.neg j).target B (q j))).arr
          R.g j ⊚ Y = Q ⊚ R.g j ∧ R.b j ⊚ (e.cols (c.neg j).ambient).arr = Q ⊚ R.b j)

end Ribbon

class Evaluator : Prop where
  evaluate {C : Sheet} [C.Linear KB] [C.Ab] [C.Length] [C.Complete] {W : C.Ob}
    {I : Type} [Fintype I] [DecidableEq I] [DecidableEq Γ] {A p q} {c : Incidence A p q} {B T}
    (r : Realization c B T) (hs : T.IsSymm) (P : GaugeOp W I)
    (reg : W.Col → C.Cut → Prop) :
    (∃ R, Ribbon.Raw R r P reg) ∧ ∃ R, Ribbon.Eval R r P reg

end C11.Moment
end OAI.NumberTheory.BSD.RADCOM
