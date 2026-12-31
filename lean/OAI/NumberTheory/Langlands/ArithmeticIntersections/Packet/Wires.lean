module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Word
public import OAI.NumberTheory.Langlands.Ctx.Emb.Position

/-! # Arithmetic wires -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

/-- Assignment of a neutral positive-rank bundle to each wire type. -/
structure Wires (R : Arith) where
  bundle : Tag → R.Bundle
  neutral (k : Tag) : (bundle k).Neutral
  pos (k : Tag) : 0 < (bundle k).rank

namespace Wires

variable {R : Arith} (S : Wires R)

def label (k : Tag) : R.B := (S.bundle k).inB

def eval (X : Ctx Tag) : R.Bundle :=
  X.eval S.label

theorem eval_induction {P : R.Bundle → Prop} (unit : P R.unit)
    (base : ∀ k, P (S.bundle k))
    (tensor : ∀ {A B}, P A → P B → P (A.tensor B))
    (X : Ctx Tag) : P (S.eval X) := by
  induction X using Ctx.induction with
  | one => exact unit
  | leaf k => exact base k
  | pair X Y px py => exact tensor px py

theorem pos_eval (X : Ctx Tag) : 0 < (S.eval X).rank := by
  refine S.eval_induction (P := fun A => 0 < A.rank) ?_ S.pos ?_ X
  · exact zero_lt_one.trans_eq R.rank_unit.symm
  · intro A B ha hb
    exact (mul_pos ha hb).trans_eq (R.rank_tensor A.gen B.gen).symm

theorem rank_eval (h : ∀ k, (S.bundle k).rank = 1)
    (X : Ctx Tag) : (S.eval X).rank = 1 := by
  refine S.eval_induction (P := fun A => A.rank = 1) R.rank_unit h ?_ X
  intro A B ha hb
  exact (R.rank_tensor A.gen B.gen).trans ((congrArg₂ (· * ·) ha hb).trans (one_mul _))

/-- Word bundle. -/
def obj (X : Word) := S.eval X.toCtx

theorem obj_leaf (k : Tag) : S.obj (.leaf k) = S.bundle k := rfl

theorem obj_pair (X Y : Word) :
    S.obj (X.pair Y) = (S.obj X).tensor (S.obj Y) := rfl

theorem pos_obj (X : Word) : 0 < (S.obj X).rank := S.pos_eval _

theorem rank_obj (h : ∀ k, (S.bundle k).rank = 1)
    (X : Word) : (S.obj X).rank = 1 := S.rank_eval h _

/-- Port for an embedding of words. -/
def port {X Y : Word} (f : X.Ar Y) : Port (S.obj X).inB (S.obj Y).inB :=
  f.port S.label

end Wires
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
