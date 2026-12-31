module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Twist
public import OAI.NumberTheory.Langlands.TensorScalar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormInterval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistDegree

/-!
# Principal budget of a generic scalar
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


variable {R : Arith} {x : Mor (tUnit R.G) (tUnit R.G)} {D : R.Twist}

lemma unit_budget :
    R.unit.Budget R.unit x D ↔ (0 : R.UnitForm).Integral D.form x := by
  rw [Bundle.budget_form_iff]
  rw [show D.form +ᵥ R.unit.form = D.form from add_zero D.form]
  rfl

lemma unit_budget_aid : R.unit.Budget R.unit (aid _) D ↔ 0 ≤ D := by
  rw [unit_budget]
  exact (Form.le_iff 0 D.form).symm

lemma principal_budget (e : IsoA (tUnit R.G) (tUnit R.G)) :
    ∃ D : R.Twist, D.deg = 0 ∧ R.unit.Budget R.unit e.hom D ∧
      R.unit.Budget R.unit e.inv (-D) := by
  let O : R.UnitForm := 0
  let D : R.Twist := ⟨O.reframe e, O.reframe e.symm, by
    change O.reframe e +ᵥ _ = _
    rw [← Form.vadd_reframe, show O.reframe e +ᵥ O = _ from add_zero (O.reframe e),
      ← Form.reframe_trans, show e.trans e.symm = IsoA.refl _ from IsoA.ext e.hom_inv, Form.reframe_refl]⟩
  exact ⟨D, (O.deg_reframe e).trans Twist.deg_zero,
    unit_budget.mpr (O.integral_reframe_hom e), unit_budget.mpr (O.integral_reframe_hom e.symm)⟩

lemma Bundle.Budget.scalarAction (h : R.unit.Budget R.unit x D) (A : R.Bundle) :
    A.Budget A (tScalar x A.gen) D := by
  rw [unit_budget] at h
  rw [budget_form_iff, Form.vadd_def]
  have i := (R.unit.form.tensor A.form).integral_reframe_inv (tLUnit A.gen)
  rw [Form.reframe_tLUnit] at i
  exact i.seq ((h.tensor A.form.integral_aid).seq
    ((D.form.tensor A.form).integral_reframe_hom (tLUnit A.gen)))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
