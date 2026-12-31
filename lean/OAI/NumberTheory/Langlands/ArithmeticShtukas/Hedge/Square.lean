module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge.Rename

/-!
# Recognition of squares of coefficient categories
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge

universe u

open scoped Ac
open WireSys

variable {C D : Ac.{u}} [Tensor C] [Tensor D]
variable {S S' : WireSys C} {T T' : WireSys D}

variable (F : TFun C.op D) (hf : ∀ Y, ∃ X, Nonempty (IsoA (F X) Y))
variable (e : S.op.Emb (T.pull F)) (he : e.Surjective) (m : T.op.Model)
variable (e' : S'.op.Emb (T'.pull F)) (he' : e'.Surjective) (m' : T'.op.Model)

local notation "R" => renameDual F hf e he m
local notation "R'" => renameDual F hf e' he' m'

/-- Same models under reversal, same functor on them, same marking. -/
@[implicit_reducible]
def renameDualSquare (w : WireSquare m.wire m'.wire) :
    WireSquare (R).wire (R').wire where
  emb := w.emb
  scales := w.scales
  iso := (w.iso.pre F.op).copyEnds (TFun.seq_assoc ..).symm rfl

variable (w : WireSquare m.wire m'.wire)
local notation "r" => renameDualSquare F hf e he m e' he' m' w

set_option backward.isDefEq.respectTransparency.types false in
/-- If the square represents `k` on cuts, so it still does after renaming,
for the corresponding embedding on primal cuts. -/
theorem renameDualSquare_represents (k : T.Emb T')
    (h : w.cut.comp m.cut = m'.cut.comp k.op) :
    ∃ j : S.Emb S',
      (r).cut.comp (R).cut = (R').cut.comp j ∧
      ∀ {X} (p : S.pred X), e' (S'.toOp _ (j p)) = k (e (S.toOp _ p)) := by
  let j := (R').read.comp ((r).cut.comp (R).cut)

  have eqn {X} (p : S.pred X) : (R').cut (j p) = (r).cut ((R).cut p) := (R').cut_read _
  refine ⟨j, Emb.ext (fun p => (eqn p).symm), ?_⟩
  intro X p
  apply (T'.toOp _).injective
  apply m'.cut.injective
  calc
    _ = (r).cut ((R).cut p) := eqn p
    _ = _ := congrArg (fun i : T.op.Emb _ => i (T.toOp _ (e (S.toOp _ p)))) h

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hedge
