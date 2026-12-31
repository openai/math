module

public import OAI.NumberTheory.Langlands.AF.ExprGenerates.MinusGen
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.CutForm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap

/-! Minus resolution from line resolution -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {R S : Arith} {m : Map R S}

public theorem Map.CutExact.le_unit (h : m.CutExact) (x y : R.UnitForm) :
    m.unitForm x ≤ m.unitForm y ↔ x ≤ y := by
  refine ⟨fun k => (h.le_form ..).mp ?_, fun k => m.unitForm_mono k⟩
  simpa only [TMap.unitForm, ← Form.reframe_trans, IsoA.symm_trans_self, Form.reframe_refl]
    using Form.reframe_mono k m.tg.unit

public theorem MinusClosed.preimage {J : Set S.UnitForm}
    (hJ : MinusClosed J) (h : m.CutExact) :
    MinusClosed (m.unitForm ⁻¹' J) where
  zero_mem := by rw [Set.mem_preimage, m.unitForm_zero]; exact hJ.zero_mem
  add_mem hx hy := by rw [Set.mem_preimage, m.unitForm_add]; exact hJ.add_mem hx hy
  nonpos hx := by rw [← h.le_unit, m.unitForm_zero]; exact hJ.nonpos hx

public theorem minusProof [LineResolutionAPI] : MinusAPI where
  valid M J hJ := by
    apply M.resMinus_valid_of_exists
    obtain ⟨H,h⟩ := LineResolutionAPI.exists_valid M (fun x : J => x.val)
    exact ⟨H.toResolution, h.full,
      h.generates.minus (hJ.preimage h.cutExact)
        (fun i => by rw [Set.mem_preimage, h.realize_line]; exact i.2),
      h.realize_cut, (fun x hx => ⟨_, h.realize_line ⟨x,hx⟩⟩), h.cutExact⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
