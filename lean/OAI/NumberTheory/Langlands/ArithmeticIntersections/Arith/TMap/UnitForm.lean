module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Forms
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormUnit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap

/-! # Map on unit forms -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap

open scoped Ac

variable {R S : Arith} (m : TMap R S)

/-- The image unit form, reanchored along the unit constraint. -/
def unitForm (l : R.UnitForm) : S.UnitForm :=
  (m.form l).reframe m.tg.unit.symm

theorem unitForm_mono : Monotone m.unitForm :=
  fun _ _ h => Form.reframe_mono (m.form_mono h) _

@[simp] theorem unitForm_zero : m.unitForm 0 = 0 := by
  change (m.form R.unit.form).reframe _ = S.unit.form
  rw [m.form_unit, ← Form.reframe_trans]
  simp

theorem form_vadd {P : R.G} (l : R.UnitForm) (X : Form P) :
    m.form (l +ᵥ X) = m.unitForm l +ᵥ m.form X := by
  rw [Form.vadd_def, Form.vadd_def, m.form_reframe, m.form_tensor, unitForm,
    Form.tensor_reframe_left, ← Form.reframe_trans, ← Form.reframe_trans]
  congr 1
  apply IsoA.ext
  change (m.tg.mul ..).hom ≫ₐ _ = m.tg.unit.inv ▷ₐ m.g P ≫ₐ _
  rw [← m.tg.lunit P, ← Mor.seq_assoc, tMap_seq_tMap]
  simp
  rfl

@[simp] theorem unitForm_add (l l' : R.UnitForm) :
    m.unitForm (l + l') = m.unitForm l + m.unitForm l' := by
  change (m.form (l +ᵥ l')).reframe _ = m.unitForm l +ᵥ _
  rw [form_vadd, Form.vadd_reframe]
  rfl

def unitFormHom : R.UnitForm →+ S.UnitForm where
  toFun := m.unitForm
  map_zero' := m.unitForm_zero
  map_add' := m.unitForm_add

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TMap
