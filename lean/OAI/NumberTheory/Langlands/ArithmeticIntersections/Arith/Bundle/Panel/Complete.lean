module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormPole
public import Mathlib.Topology.MetricSpace.Isometry
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricIntegral

/-!
# Completeness of panels
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel

variable {R : Arith} {A : R.Bundle}

theorem isGLB_form_inf (x y : A.Panel) : IsGLB {x.form, y.form} (x ⊓ y).form := by
  constructor
  · rintro _ (rfl|rfl)
    · exact (form_le_form _ _).mpr inf_le_left
    · exact (form_le_form _ _).mpr inf_le_right
  · intro L h
    have hx : L ≤ x.form := h (by simp)
    have hy : L ≤ y.form := h (by simp)
    have e := form_ofForm L (hx.trans x.form_le)
    rw [← e] at hx hy ⊢
    rw [form_le_form] at hx hy ⊢
    exact le_inf hx hy

@[simp] theorem edist_form (x y : A.Panel) : edist x.form y.form = edist x y := by
  rw [Form.edist_glb (isGLB_form_inf x y),
    Form.edist_of_le ((form_le_form _ _).mpr inf_le_left),
    Form.edist_of_le ((form_le_form _ _).mpr inf_le_right),
    deg_form, deg_form, deg_form,
    ← ENNReal.ofReal_add (sub_nonneg.mpr (rk_mono inf_le_left))
      (sub_nonneg.mpr (rk_mono inf_le_right)),
    edist_dist, dist_eq_rdist, rdist_eq]
  congr 1
  linarith only [rk_sup_add_rk_inf x y]

theorem isometry_form : Isometry (form (A := A)) := edist_form

theorem range_form : Set.range (form (A := A)) = Set.Iic A.form :=
  Set.Subset.antisymm (Set.range_subset_iff.mpr form_le) fun L h => ⟨_,form_ofForm L h⟩

instance [FormComplete R] : CompleteSpace A.Panel := by
  apply (completeSpace_iff_isComplete_range (isometry_form (A := A)).isUniformInducing).mpr
  rw [range_form]
  exact isClosed_Iic.isComplete

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Panel
