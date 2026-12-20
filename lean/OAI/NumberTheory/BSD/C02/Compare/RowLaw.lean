module

public import OAI.NumberTheory.BSD.C02.Assign.RowWeb
public import OAI.NumberTheory.HeckeWeil.AR.CallLaw
public import Mathlib.MeasureTheory.Group.Convolution
import OAI.NumberTheory.BSD.C02.Backup.Web
import OAI.NumberTheory.HeckeWeil.AR.ProductProof

noncomputable section
namespace OAI.NumberTheory.BSD.C02
open MeasureTheory HeckeWeil.AR

namespace RowWeb

variable {I : Type*} {Site : Type} {C : Catalog Site} (W : RowWeb I C)
  {R S : Rack C} {A B : Row I}

public theorem displ_move (e : R.Iso S) (a : A.Iso B) (x y : W R A) :
    displ (W.move e a x) (W.move e a y) = displ x y := by
  have h : call (W.move e a x) (W.move e a y) = call x y := funext fun _ => by
    unfold call gap
    rw [← move_shift, ← move_inf, len_move, len_move]
  unfold displ
  rw [h]

variable [W.Orthogonal]
attribute [local instance] productDisplAPI

public theorem displ_ten (x x' : W R A) (y y' : W S B) :
    displ (W.ten x y) (W.ten x' y') = (displ x x').conv (displ y y') := by
  refine displ_prod (W.rate_one ..) (W.rate_one ..) W.ten ?_
    (fun _ _ _ => W.shift_ten ..) W.ten_shift ?_ _ _ _ _
  · intro x x' y y' hx hy
    apply le_trans (b := W.ten x' y)
    · rw [← inf_eq_left, ← inf_ten, inf_eq_left.mpr hx]
    · rw [← inf_eq_left, ← ten_inf, inf_eq_left.mpr hy]
  · intro x x' y y'
    rw [dist_comm, Orthogonal.sq, dist_comm x' x, dist_comm y' y]

end RowWeb
end OAI.NumberTheory.BSD.C02
