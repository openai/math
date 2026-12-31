module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormPole
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormPoleBasic

/-!
# Tensoring scales pole size

Class `FormScales`: this holds in ambient arithmetics (including
infinite pole sizes, any spectator). See `FormScalesClosure`.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac ENNReal

class FormScales (R : Arith) : Prop where
  right {X Y H : R.G} (M : Form X) (N : Form Y) (f : Mor X Y) (L : Form H) :
    (M.tensor L).pole (N.tensor L) (f ⊗ₐ aid H) =
      ENNReal.ofReal (R.rank H) * M.pole N f
  left {X Y H : R.G} (M : Form X) (N : Form Y) (f : Mor X Y) (L : Form H) :
    (L.tensor M).pole (L.tensor N) (aid H ⊗ₐ f) =
      ENNReal.ofReal (R.rank H) * M.pole N f

namespace Form

variable {R : Arith} [FormScales R] {X Y H : R.G}

theorem edist_tRight_scale (M N : Form X) (L : Form H) :
    edist (M.tensor L) (N.tensor L) =
      ENNReal.ofReal (R.rank H) * edist M N := by
  rw [edist_eq, edist_eq, ← tMap_aid,
    FormScales.right, FormScales.right, mul_add]

theorem integral_tRight_iff (p : 0 < R.rank H) (M : Form X) (N : Form Y)
    (f : Mor X Y) (L : Form H) :
    (M.tensor L).Integral (N.tensor L) (f ⊗ₐ aid H) ↔ M.Integral N f := by
  rw [← pole_eq_zero, ← pole_eq_zero, FormScales.right, mul_eq_zero,
    or_iff_right (ENNReal.ofReal_pos.mpr p).ne']

theorem le_tRight_iff (p : 0 < R.rank H) (M N : Form X) (L : Form H) :
    M.tensor L ≤ N.tensor L ↔ M ≤ N := by
  rw [← pole_aid_eq_zero, ← pole_aid_eq_zero, ← tMap_aid,
    FormScales.right, mul_eq_zero, or_iff_right (ENNReal.ofReal_pos.mpr p).ne']

theorem eq_tRight_iff (p : 0 < R.rank H) (M N : Form X) (L : Form H) :
    M.tensor L = N.tensor L ↔ M = N := by
  rw [← edist_eq_zero, edist_tRight_scale,
    mul_eq_zero, or_iff_right (ENNReal.ofReal_pos.mpr p).ne', edist_eq_zero]

theorem finite_tRight_iff (p : 0 < R.rank H) (M N : Form X) (L : Form H) :
    edist (M.tensor L) (N.tensor L) < ∞ ↔ edist M N < ∞ := by
  rw [edist_tRight_scale, ENNReal.mul_lt_top_iff]
  simp [(ENNReal.ofReal_pos.mpr p).ne']
  intro h
  simp [h]

theorem edist_tLeft_scale (M N : Form X) (L : Form H) :
    edist (L.tensor M) (L.tensor N) =
      ENNReal.ofReal (R.rank H) * edist M N := by
  rw [edist_eq, edist_eq, ← tMap_aid,
    FormScales.left, FormScales.left, mul_add]

theorem integral_tLeft_iff (p : 0 < R.rank H) (M : Form X) (N : Form Y)
    (f : Mor X Y) (L : Form H) :
    (L.tensor M).Integral (L.tensor N) (aid H ⊗ₐ f) ↔ M.Integral N f := by
  rw [← pole_eq_zero, ← pole_eq_zero, FormScales.left, mul_eq_zero,
    or_iff_right (ENNReal.ofReal_pos.mpr p).ne']

theorem le_tLeft_iff (p : 0 < R.rank H) (M N : Form X) (L : Form H) :
    L.tensor M ≤ L.tensor N ↔ M ≤ N := by
  rw [← pole_aid_eq_zero, ← pole_aid_eq_zero, ← tMap_aid,
    FormScales.left, mul_eq_zero, or_iff_right (ENNReal.ofReal_pos.mpr p).ne']

theorem eq_tLeft_iff (p : 0 < R.rank H) (M N : Form X) (L : Form H) :
    L.tensor M = L.tensor N ↔ M = N := by
  rw [← edist_eq_zero, edist_tLeft_scale,
    mul_eq_zero, or_iff_right (ENNReal.ofReal_pos.mpr p).ne', edist_eq_zero]

theorem finite_tLeft_iff (p : 0 < R.rank H) (M N : Form X) (L : Form H) :
    edist (L.tensor M) (L.tensor N) < ∞ ↔ edist M N < ∞ := by
  rw [edist_tLeft_scale, ENNReal.mul_lt_top_iff]
  simp [(ENNReal.ofReal_pos.mpr p).ne']
  intro h
  simp [h]

theorem finite_tensor_scale {M N : Form X} {K L : Form Y}
    (h : edist M N < ∞) (g : edist K L < ∞) :
    edist (M.tensor K) (N.tensor L) < ∞ := by
  refine (edist_triangle _ (N.tensor K) _).trans_lt ?_
  rw [edist_tRight_scale, edist_tLeft_scale]
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top h,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top g⟩

end Form
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
