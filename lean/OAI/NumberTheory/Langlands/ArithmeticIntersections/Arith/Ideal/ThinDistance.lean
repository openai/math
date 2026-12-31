module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ideal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormUnit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IdealBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac ENNReal

variable {R : Arith}

lemma Ideal.distance_estimate {I J : R.Ideal} (A : R.Bundle) (U : Sb A.obj)
    (h : J ≤ I) (k : J.act _ ≤ U) (u : IsTorsion U.quot)
    {d : ℝ} (hd : A.rank * (2*J.mass - I.mass) - R.deg U.quot ≤ d) :
    ∃ D ≤ A.form, A.shadow D = U ∧ edist D (I.form +ᵥ A.form) ≤ ENNReal.ofReal d := by
  obtain ⟨D,l,rfl⟩ := A.exists_shadow U ((A.fiber_eq_top _).mpr u)
  have ja : J.form +ᵥ A.form ≤ A.form :=
    calc _ ≤ (0 : R.UnitForm) +ᵥ A.form := Form.vadd_mono J.le_unit le_rfl
         _ = _ := zero_vadd _ _
  rw [act_shadow, A.shadow_le_shadow ja l] at k
  have i := Form.vadd_mono (show J.form ≤ I.form from h) (le_refl A.form)
  refine ⟨D,l,rfl,(edist_triangle _ (J.form +ᵥ A.form) _).trans ?_⟩
  rw [edist_comm D, Form.edist_of_le k, Form.edist_of_le i, ← ENNReal.ofReal_add
    (sub_nonneg.mpr (Form.deg_mono k)) (sub_nonneg.mpr (Form.deg_mono i))]
  apply ENNReal.ofReal_le_ofReal
  rw [R.deg_quot, A.deg_shadow l, mass_eq, mass_eq] at hd
  simp only [Form.vadd_def, Form.deg_reframe, Form.deg_tensor, A.deg_form]
  rw [rank_unit]
  unfold Bundle.rank Bundle.deg at *
  refine le_trans ?_ hd
  exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
