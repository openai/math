module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.CutForm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormRealize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport

/-! Lifting forms of a tensor realization through a map -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

open scoped Ac

variable {R S : Arith} {C : Ac} [Tensor C] (m : Map R S)

public theorem pull_reform (hc : m.CutExact)
    (F : TFun C R.G) (D : Reform (F.seq m.gT))
    (h : ∀ X, ∃ L, m.form L = D.form X) :
    ∃ D' : Reform F, ∀ X, m.form (D'.form X) = D.form X := by
  choose L e using h
  exact ⟨{
    form := L
    integral f := (hc.form_integral_iff ..).mp (by rw [e,e]; exact D.integral f)
    tensor X Y := hc.injective_form (by
      rw [m.form_reframe, m.form_tensor, e, e, e, ← Form.reframe_trans]
      exact D.tensor X Y)
    unit := hc.injective_form (by
      rw [m.form_reframe, m.form_unit, e, ← Form.reframe_trans]
      exact D.unit)
  }, e⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map
