module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel.CostTensor
public import OAI.NumberTheory.Langlands.Sb.BoxPlus
import OAI.NumberTheory.Langlands.SatTensor

/-!
# Cage

Take a cylinder and throw in an external cylinder cut.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel

variable {R : Arith} {A B : R.Bundle}

noncomputable def cage (y : B.Panel) (X : A.Cut) : (A.tensor B).Panel :=
  ((⊤ : A.Panel).tensor y).widen (X.tensor ⊤)

namespace Bound

variable [IsDense R] {y z : B.Panel} (hy : y.Bound)
include hy

theorem sb_cage {X : A.Cut} (hX : A.Rational X) :
    (y.cage X).sb = (A.sat X).boxPlus y.sb := by
  rw [cage, (bound_top.tensor hy).widen_of_rat (hX.tensor B.rational_top),
    sb_adjoin, sb_tensor, sb_top, hX.sat_tensor B.rational_top, sat_top,
    Sb.boxPlus, Sb.tensor_top, Sb.top_tensor, sup_comm]

variable [FormComplete R]

theorem colen_cage (X : A.Cut) : (y.cage X).colen = (A.rank - rk X) * y.colen := by
  have h := bound_top.cost_tensor hy X ⊤
  rw [hy.cost_top, top_cost, cost] at h
  have h₂ := colen_tensor (⊤ : A.Panel) y
  rw [colen_top, colen] at h₂
  rw [colen, cage]
  linarith only [h,h₂]

theorem cage_mono (h : y ≤ z) (X : A.Cut) : y.cage X ≤ z.cage X :=
  (bound_top.tensor hy).widen_le (tensor_mono le_rfl h) _

theorem sup_cage (hz : z.Bound) (X : A.Cut) :
    (y ⊔ z).cage X = y.cage X ⊔ z.cage X := by
  have h := scalesGap_tensor_left (B := B) (⊤ : A.Panel)
  apply le_antisymm _ (sup_le (hy.cage_mono le_sup_left X) (hz.cage_mono le_sup_right X))
  rw [cage, h.sup, (bound_top.tensor hy).widen_eq le_sup_left]
  exact sup_le le_sup_left (sup_le ((bound_top.tensor hy).le_widen _ |>.trans le_sup_left)
    ((bound_top.tensor hz).le_widen _ |>.trans le_sup_right))

theorem gap_cage (hz : z.Bound) (X : A.Cut) :
    gap (y.cage X) (z.cage X) = (A.rank - rk X) * gap y z := by
  rw [gap_colen, gap_colen, ← hy.sup_cage hz, (hy.mono le_sup_left).colen_cage,
    hz.colen_cage, mul_sub]

theorem inf_cage (hz : z.Bound) (X : A.Cut) :
    (y ⊓ z).cage X = y.cage X ⊓ z.cage X := by
  apply eq_of_le_of_rk_ge (le_inf ((hy.inf hz).cage_mono inf_le_left X)
    ((hy.inf hz).cage_mono inf_le_right X))
  have h := hy.gap_cage hz X
  have h₂ := hy.colen_cage X
  have h₃ := (hy.inf hz).colen_cage X
  rw [gap, gap] at h
  rw [colen, colen] at h₂ h₃
  linarith only [h,h₂,h₃]

theorem cage_widen (X : A.Cut) (Y : B.Cut) :
    (y.widen Y).cage X =
      ((⊤ : A.Panel).tensor y).widen (X.tensor ⊤ ⊔ (⊤ : A.Cut).tensor Y) := by
  rw [cage, (bound_top.tensor hy).widen_eq (tensor_mono le_rfl (hy.le_widen Y)),
    (bound_top.tensor hy).widen_cross, hy.widen_top_tensor]

theorem cage (X : A.Cut) : (y.cage X).Bound := (bound_top.tensor hy).widen _

end Bound

variable [IsDense R] [FormComplete R] {y : B.Panel}

theorem cage_eq {c : R.Curtain} (h : c.panel B ≤ y) (X : A.Cut) :
    y.cage X = ((c.panel A).widen X).tensor ⊤ ⊔ (⊤ : A.Panel).tensor y := by
  rw [cage, (bound_top.tensor (c.bound B)).widen_eq (tensor_mono le_rfl h),
    c.top_tensor_panel, ← c.panel_tensor_top, (c.bound A).widen_tensor_top]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel
