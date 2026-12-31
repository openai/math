module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.QLoss
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SharpDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Sharp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SizeBasic
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Loss on a quotient for a sharp isogeny
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith} [TotalKit R] {v : Place R}

theorem Sharp.coker_total {X Y : R.C} [IsBundle X] [IsBundle Y] {f : Mor X Y}
    (h : v.Sharp f) :
    v.total f.range.quot = R.deg f.range.quot := by
  have := torsion_isogeny h.generic
  refine le_antisymm (v.isBoundedSize_total.le_deg _) ?_
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨a,b,_,k⟩ := h.approx ε he
  rw [v.kerDeg_reduce a b (rk_isogeny h.generic), R.deg_exact (seq_isogeny h.generic),
    add_sub_cancel_left] at k
  exact k.le.trans (add_le_add (TotalKit.deg_reduce_le v a b _) le_rfl)

theorem Sharp.lossAt {X : R.C} [IsBundle X] {A : R.Bundle} {f : Mor X A.obj}
    (h : v.Sharp f) (Y : A.Cut) :
    A.LossAt v f Y := by
  have := torsion_isogeny h.generic
  have ep := Sb.quotOfLE_epic (show f.range ≤ f.range ⊔ A.sat Y from le_sup_left)
  have : IsTorsion (A.qLoss f Y) := IsTorsion.of_epic ep
  refine le_antisymm (v.isBoundedSize_total.le_deg _) ?_
  have k := v.isBoundedSize_total.compl.le_of_epic ep
  rw [Pi.sub_apply, Pi.sub_apply, h.coker_total, sub_self] at k
  exact sub_nonpos.mp k

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
