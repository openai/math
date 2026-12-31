module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel.Cage
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pre
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.SatTensor

/-!
# Comparing cages along a map of the kernel bundles
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel

open scoped Ac

variable {R : Arith} {A A' B B' : R.Bundle}
  (f : Mor A.obj A'.obj) (g : Mor B.obj B'.obj)

theorem tensor_le_pre {x : A.Panel} {x' : A'.Panel} {y : B.Panel} {y' : B'.Panel}
    (hx : x ≤ x'.pre f) (hy : y ≤ y'.pre g) :
    x.tensor y ≤ (x'.tensor y').pre (f ⊗ₐ g) := by
  rw [← sb_le_sb, sb_pre, ← Mor.push_le_iff] at hx hy ⊢
  rw [sb_tensor, sb_tensor, Sb.push_tensor]
  exact Sb.tensor_mono hx hy

theorem pre_tensor_top (x' : A'.Panel) :
    (x'.tensor (⊤ : B.Panel)).pre (B := A.tensor B) (f ▷ₐ B.obj) =
      (x'.pre f).tensor (⊤ : B.Panel) := by
  rw [← sb_inj, sb_pre, sb_tensor, sb_tensor, sb_pre, sb_top, Sb.tensor_top, Sb.tensor_top]
  exact ((R.exact_right _).sub_pull ..).symm

theorem top_tensor_le_pre (y : B.Panel) :
    (⊤ : A.Panel).tensor y ≤ ((⊤ : A'.Panel).tensor y).pre (f ▷ₐ B.obj) := by
  exact tensor_le_pre f (aid _) (by simp) (by simp)

variable [IsDense R] [FormComplete R] {X : A.Cut} {X' : A'.Cut} {c : R.Curtain}

theorem pre_cage
    (hpre : ((c.panel A').widen X').pre f = (c.panel A).widen X)
    (hcork : A.rank - rk X = A'.rank - rk X')
    {y : B.Panel} (hy : c.panel B ≤ y) :
    (y.cage X').pre (f ▷ₐ B.obj) = y.cage X := by
  have e : ((c.panel B).cage X').pre (f ▷ₐ B.obj) = (c.panel B).cage X := by
    rw [cage, c.top_tensor_panel, ← c.panel_tensor_top,
      (c.bound A').widen_tensor_top, pre_tensor_top, hpre,
      cage, c.top_tensor_panel, ← c.panel_tensor_top, (c.bound A).widen_tensor_top]
  symm
  apply eq_of_le_of_rk_ge
  · rw [cage_eq hy, cage_eq hy, ← hpre, ← pre_tensor_top]
    exact sup_le (pre_mono _ le_sup_left)
      ((top_tensor_le_pre f y).trans (pre_mono _ le_sup_right))
  · have h := gap_pre_le (B := A.tensor B) (f ▷ₐ B.obj) (y.cage X') ((c.panel B).cage X')
    have j := (c.bound B).mono hy
    rw [j.gap_cage (c.bound B), ← hcork, ← j.gap_cage (c.bound B), gap,
      inf_eq_right.mpr (pre_mono _ ((c.bound B).cage_mono hy X'))] at h
    dsimp only at h
    rw [e, gap,
      inf_eq_right.mpr ((c.bound B).cage_mono hy X)] at h
    exact (sub_le_sub_iff_right _).mp h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel
