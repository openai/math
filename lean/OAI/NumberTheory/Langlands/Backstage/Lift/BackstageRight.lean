module

public import OAI.NumberTheory.Langlands.Backstage.Lift.BackstageCuts
import OAI.NumberTheory.Langlands.AFBasic

@[expose] public section

namespace OAI.NumberTheory.Langlands.Backstage.Lift

open CategoryTheory.Langlands

open scoped Ac

variable {C M : Ac} [Tensor C] {W : Backstage C M}
  {X Y : C}

@[instance_reducible]
def padRight (A : W.Lift X) (Y : C) : W.Lift (X ⊗ₒ Y) :=
  (A.pad Y).move (tBraid Y X)

lemma has_braid (A : W.Lift X) (Y : C) :
    (A.pad Y).Has (A.padRight Y) (tBraid Y X) :=
  has_move ..

lemma cut_padRight [Abel C] [Abel M] [TensorExact C] (hw : W.Good) (A : W.Lift X)
    (Y : C) (S : Sb A.obj) :
    (A.padRight Y).cut ((W.act.left Y).sub S) = (tRight Y).sub (A.cut S) := by
  unfold padRight
  rw [cut_move, cut_pad hw]
  generalize A.cut S = U
  rw [← U.range_incl, (tRight_exact Y).sub_range, (tLeft_exact Y).sub_range,
    ← Mor.range_seq]
  change (Y ◁ₐ U.incl ≫ₐ (tBraid Y X).hom).range = (U.incl ▷ₐ Y).range
  rw [tBraid_nat, (tBraid ..).hom_epic.range_seq]

end OAI.NumberTheory.Langlands.Backstage.Lift
