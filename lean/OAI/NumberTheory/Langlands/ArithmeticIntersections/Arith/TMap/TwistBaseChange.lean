module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap.UnitForm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Twist
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap

/-!
# Twists along a tensor map

Used for ordinary coordinates through strong maps and rescaling.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


namespace TMap

variable {R S : Arith} (m : TMap R S)

def twist (D : R.Twist) : S.Twist where
  form := m.unitForm D.form
  anti := m.unitForm D.anti
  cancel := by rw [← unitForm_add, D.cancel, unitForm_zero]

theorem twist_zero : m.twist 0 = 0 := Twist.ext m.unitForm_zero

theorem twist_add (D E : R.Twist) : m.twist (D + E) = m.twist D + m.twist E :=
  Twist.ext (m.unitForm_add _ _)

theorem twist_neg (D : R.Twist) : m.twist (-D) = -m.twist D := Twist.ext rfl

theorem twist_mono : Monotone m.twist :=
  fun _ _ e => m.unitForm_mono e

theorem budget {A B : R.Bundle} {f D} (h : A.Budget B f D) :
    (m.bundle A).Budget (m.bundle B) (m.g.map f) (m.twist D) := by
  have e := m.integral_form_map _ _ ((Bundle.budget_form_iff).mp h)
  rw [form_vadd, m.form_bundle, m.form_bundle] at e
  exact Bundle.budget_form_iff.mpr e

end TMap
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
