module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Tape

/-! # Slice identifications on public registers -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage

open Arith Filter

variable {B : Base} {K : LabelKit} {o : Loom K}
  [LengthComplete B.R.G] (S : Stage B o)

def bin (d : Slice) : SGBin (S.regs d.lhs).toSGFun (S.regs d.rhs).toSGFun
    (S.regs d.total).toSGFun :=
  (o.grid.bin d).post S.proto.toSGFun

/-- Integral identification at a slice. -/
def join (d : Slice) (A) : (S.row d.lhs A * S.row d.rhs A).Iso (S.row d.total A) :=
  (S.bin d).iso A

theorem join_eq (d : Slice) (A) :
    S.join d A = o.grid.join S.proto.toSGFun d A := rfl

def square (t : Time) :
    SGBin (S.regs t.half).toSGFun (S.regs t.half).toSGFun (S.regs t).toSGFun :=
  S.bin (.plus t.half t.half t (add_halves _))

variable {T : LMS B.R.B} {A : Lab K} (x : ∀ t, T (S.row t A))

theorem combines_def (d : Slice) :
    S.Combines x d ↔
      T.act (S.join d A) (T.mul (x d.lhs) (x d.rhs)) = x d.total := Iff.rfl

theorem woven_def :
    S.Woven x ↔ ∀ᶠ d in Slice.tests, S.Combines x d := Iff.rfl

variable {S x}

theorem woven_of_all (h : ∀ d, S.Combines x d) : S.Woven x :=
  (S.woven_def x).mpr (.of_forall h)

theorem Woven.plus (h : S.Woven x) (s t u : Time) (he) :
    S.Combines x (.plus s t u he) :=
  Slice.tests_plus ((S.woven_def x).mp h) ..

theorem Woven.square (h : S.Woven x) (t : Time) :
    T.act ((S.square t).iso A) (T.mul (x t.half) (x t.half)) = x t :=
  h.plus t.half t.half t (add_halves _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage
