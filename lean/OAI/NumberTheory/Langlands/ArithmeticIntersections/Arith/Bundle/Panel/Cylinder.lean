module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PanelTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel.WidenOps
import OAI.NumberTheory.Langlands.Sb.SbTensorLimit
import OAI.NumberTheory.Langlands.SatTensor

/-!
# Cylinders

A widened panel extends externally as the corresponding widening.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel

variable {R : Arith} {A B : R.Bundle}

theorem colen_tensor (x : A.Panel) (y : B.Panel) :
    (x.tensor y).colen = A.rank * y.colen + x.colen * B.rank := by
  rw [colen, ← rk_top, ← top_tensor_top, rk_tensor, rk_tensor, rk_top, rk_top, colen, colen]
  ring

@[simp] theorem bound_top : (⊤ : A.Panel).Bound := ⟨0,le_top⟩

variable [IsDense R] [FormComplete R]

namespace Bound

theorem widen_tensor_top {x : A.Panel} (hx : x.Bound) (X : A.Cut) :
    (x.tensor (⊤ : B.Panel)).widen (X.tensor ⊤) = (x.widen X).tensor ⊤ := by
  refine A.dense.denseRange_val.induction_on X ?_ ?_
  · exact isClosed_eq
      ((hx.tensor bound_top).continuous_widen.comp (Sb.scalesGap_tensor_right ⊤).continuous)
      ((scalesGap_tensor_right ⊤).continuous.comp hx.continuous_widen)
  · rintro ⟨X,hX⟩
    change A.Rational X at hX
    rw [(hx.tensor bound_top).widen_of_rat (hX.tensor B.rational_top), hx.widen_of_rat hX,
      ← sb_inj, sb_adjoin, sb_tensor, sb_top, sb_tensor, sb_adjoin, sb_top,
      hX.sat_tensor B.rational_top, sat_top, Sb.sup_tensor]

theorem widen_top_tensor {y : B.Panel} (hy : y.Bound) (Y : B.Cut) :
    ((⊤ : A.Panel).tensor y).widen ((⊤ : A.Cut).tensor Y) = (⊤ : A.Panel).tensor (y.widen Y) := by
  refine B.dense.denseRange_val.induction_on Y ?_ ?_
  · exact isClosed_eq
      ((bound_top.tensor hy).continuous_widen.comp (Sb.scalesGap_tensor_left ⊤).continuous)
      ((scalesGap_tensor_left ⊤).continuous.comp hy.continuous_widen)
  · rintro ⟨Y,hY⟩
    change B.Rational Y at hY
    rw [(bound_top.tensor hy).widen_of_rat (A.rational_top.tensor hY), hy.widen_of_rat hY,
      ← sb_inj, sb_adjoin, sb_tensor, sb_top, sb_tensor, sb_adjoin, sb_top,
      A.rational_top.sat_tensor hY, sat_top, Sb.tensor_sup]

/-- Widening a panel twice by opposite external cuts has no join defect. -/
theorem widen_cross {z : (A.tensor B).Panel} (hz : z.Bound) (X : A.Cut) (Y : B.Cut) :
    z.widen (X.tensor ⊤ ⊔ (⊤ : A.Cut).tensor Y) =
      z.widen (X.tensor ⊤) ⊔ z.widen ((⊤ : A.Cut).tensor Y) := by
  let f (X : A.Cut) := X.tensor (⊤ : B.Cut)
  let g (Y : B.Cut) := (⊤ : A.Cut).tensor Y
  have cf : Continuous f := (Sb.scalesGap_tensor_right ⊤).continuous
  let := RankMetric.topologicalLattice (A.tensor B).Cut
  have cg : Continuous g := (Sb.scalesGap_tensor_left ⊤).continuous
  refine A.dense.denseRange_val.induction_on X ?_ ?_
  · exact isClosed_eq (hz.continuous_widen.comp (cf.sup continuous_const))
      ((hz.continuous_widen.comp cf).sup continuous_const)
  · rintro ⟨X,hX⟩
    change A.Rational X at hX
    refine B.dense.denseRange_val.induction_on Y ?_ ?_
    · exact isClosed_eq (hz.continuous_widen.comp (continuous_const.sup cg))
        (continuous_const.sup (hz.continuous_widen.comp cg))
    · rintro ⟨Y,hY⟩
      change B.Rational Y at hY
      rw [hz.widen_of_rat (hX.cross hY), hz.widen_of_rat (hX.tensor B.rational_top),
        hz.widen_of_rat (A.rational_top.tensor hY), hX.sat_cross hY, hX.sat_tensor B.rational_top,
        A.rational_top.sat_tensor hY, sat_top, sat_top, ← sb_inj, sb_sup,
        sb_adjoin, sb_adjoin, sb_adjoin, ← sup_assoc, ← sup_assoc, sup_right_comm _ _ z.sb,
        sup_idem]

end Bound
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel
