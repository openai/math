module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormPole
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor

/-!
# Ideals

Paper 2 `fc:O7:form`: an ideal is a form beneath the unit.
Fix bundles represented on the generic unit, so that an actual
inclusion in the integral unit is canonical.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac

/-- An ideal is a form below the unit. -/
@[ext] structure Ideal (R : Arith) where
  form : Form (tUnit R.G)
  le_unit : form ≤ R.unit.form

namespace Ideal

variable {R : Arith} (I : Ideal R)

theorem form_injective : Function.Injective (form (R := R)) := fun _ _ => Ideal.ext

instance : PartialOrder (Ideal R) := PartialOrder.lift form form_injective
instance : EMetricSpace (Ideal R) := EMetricSpace.induced form form_injective inferInstance
instance : One (Ideal R) := ⟨⟨R.unit.form, le_rfl⟩⟩
instance : Inhabited (Ideal R) := ⟨1⟩

theorem tensor_le (J : Ideal R) :
    (I.form.tensor J.form).reframe (tLUnit _) ≤ R.unit.form := by
  apply le_trans (Form.reframe_mono (Form.tensor_mono I.le_unit J.le_unit) _)
  rw [Form.reframe_le_iff, Bundle.tensor_form, Bundle.integral_form]
  exact ⟨_, R.unit.map_tLUnit_hom⟩

instance : Mul (Ideal R) :=
  ⟨fun I J => ⟨(I.form.tensor J.form).reframe (tLUnit _), tensor_le I J⟩⟩

@[instance_reducible] def bundle : R.Bundle := I.form.rep
theorem integral : I.bundle.Integral R.unit (aid _) :=
  I.le_unit I.bundle _ ((I.form.accepts_iff ..).mpr I.bundle.integral_aid)

/-- Inclusion ideal into unit. -/
def incl : Mor I.bundle.obj (tUnit R.C) := I.integral.choose

theorem map_incl : I.bundle.map R.unit I.incl = aid _ := I.integral.choose_spec

def sub : Sb (tUnit R.C) := I.incl.range

/-- Quotient of the unit. -/
def quot : R.C := I.sub.quot

def mass : ℝ := R.deg I.quot

/-- Image of multiplication by the ideal. -/
def act (X : R.C) : Sb X :=
  (X ◁ₐ I.incl ≫ₐ (tRUnit X).hom).range

end Ideal
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
