module
public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Action
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NeutralTensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
public import OAI.NumberTheory.BSD.RADCOM.Cat.Action.Length

/-!
# Lengths of neutral evaluations

Also registers that the
action-forgetful functor is length preserving; thus
the `Sheet.Action` API (such as `len_star_cut`) applies.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR
variable (W : Coh) [W.Here] (P : GoodSet) [W.RRegular P]

theorem rk_neutralV (w) (X : (W.R P).Ob) :
    ((W.neutralV P w).ob X).rk = X.rk * max w 0 := by
  rw [← W.r_widen, W.widen_ob_neutralV, W.r_vertex]
  rfl

theorem measured_neutralV (w) :
    (W.neutralV P w).Measured (Length.charge W.N) (max w 0) :=
  .of_obj fun X _ => W.rk_neutralV P w X

theorem lp_neutralV_one : (W.neutralV P 1).LengthPreserving := by
  apply Sheet.Map.Measured.lp
  simpa using W.measured_neutralV P 1

instance : (W.ract P).forget.LengthPreserving := W.lp_neutralV_one P

end OAI.NumberTheory.BSD.RADCOM.Coh
