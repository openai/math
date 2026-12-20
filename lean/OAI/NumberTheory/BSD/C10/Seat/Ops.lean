module

public import OAI.NumberTheory.BSD.C10.Seat.Def
public import OAI.NumberTheory.BSD.C10.Twins.Operators
public import OAI.NumberTheory.BSD.C09.Chart.Column
public import OAI.NumberTheory.BSD.C09.Chart.SubquotPi
public import OAI.NumberTheory.BSD.C09.Chart.SubquotTensor
public import OAI.NumberTheory.BSD.C11.B.Biform
import OAI.NumberTheory.BSD.C09.Quaternion.Schur

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C10.Carrier.Seat

open ShaFiniteness ShaFiniteness.Stage
instance nonempty_axis {ι : Type} [Nonempty ι] (s : C11.Shape ι) : Nonempty s.axis :=
  ⟨s.coord.symm (Classical.ofNonempty)⟩

variable {L M : Stage} [L.Tensor] [M.Tensor] {P : Carrier L M}

open Obj (Subquot)
variable {I J : Idx} {X Y : M.Obj} (S : P.Seat I X) (T : P.Seat J Y)

section

variable (s : Sheet X)

@[implicit_reducible] def sheet : P.Seat I s.obj where
  coeff := L.copies s.idx S.coeff
  sub := (Subquot.pi (fun _ : s.idx => S.sub)).along
    (P.piIso I (fun _ => S.coeff)) s.repr
  q := S.q

theorem sheet_coeff : (S.sheet s).coeff = L.copies s.idx S.coeff := rfl

theorem sheet_sub :
    (S.sheet s).sub = (Subquot.pi (fun _ : s.idx => S.sub)).along
      (P.piIso I (fun _ => S.coeff)) s.repr := rfl

theorem sheet_q : (S.sheet s).q = S.q := rfl

theorem sqIso_sheet :
    (S.sheet s).sub.SqIso (Subquot.pi (fun _ : s.idx => S.sub))
      (P.piIso I (fun _ => S.coeff)) s.repr :=
  Subquot.sqIso_along _ _ _

end

variable [M.TensorFlat]

@[implicit_reducible] def tens : P.Seat (I.sum J) (X ⊗ₒ Y) where
  coeff := S.coeff ⊗ₒ T.coeff
  sub := (S.sub.tens T.sub).along (P.block I J S.coeff T.coeff).symm (.refl _)
  q := S.q.block 0 T.q

theorem tens_coeff : (S.tens T).coeff = S.coeff ⊗ₒ T.coeff := rfl

theorem tens_sub :
    (S.tens T).sub = (S.sub.tens T.sub).along
      (P.block I J S.coeff T.coeff).symm (.refl _) := rfl

theorem tens_q : (S.tens T).q = S.q.block 0 T.q := rfl

theorem eval_tens_q (x : QCol I) (y : QCol J) :
    (S.tens T).q.eval (Matrix.fromRows x y) = S.q.eval x + T.q.eval y :=
  QHerm.eval_block_zero ..

theorem sqIso_tens :
    (S.tens T).sub.SqIso (S.sub.tens T.sub)
      (P.block I J S.coeff T.coeff).symm (.refl _) :=
  Subquot.sqIso_along _ _ _

variable (w : C11.Word X I)

@[implicit_reducible] def word : P.Seat (.of w.axis) w.obj where
  coeff := Obj.tensor (fun _ : w.idx => S.coeff)
  sub := (Subquot.tensor (fun _ : w.idx => S.sub)).along
    (P.weave I w.toShape S.coeff).symm w.repr
  q := QHerm.blocks w.coord (fun _ => S.q)

theorem word_coeff : (S.word w).coeff = Obj.tensor (fun _ : w.idx => S.coeff) := rfl

theorem word_sub :
    (S.word w).sub = (Subquot.tensor (fun _ : w.idx => S.sub)).along
      (P.weave I w.toShape S.coeff).symm w.repr := rfl

theorem word_q : (S.word w).q = QHerm.blocks w.coord (fun _ => S.q) := rfl

theorem eval_word_q (x : QCol w.axis) :
    (S.word w).q.eval x = ∑ i, S.q.eval (w.localize x i) :=
  QHerm.eval_blocks w.coord (fun _ => S.q) x

theorem sqIso_word :
    (S.word w).sub.SqIso (Subquot.tensor (fun _ : w.idx => S.sub))
      (P.weave I w.toShape S.coeff).symm w.repr :=
  Subquot.sqIso_along _ _ _

end OAI.NumberTheory.BSD.C10.Carrier.Seat
