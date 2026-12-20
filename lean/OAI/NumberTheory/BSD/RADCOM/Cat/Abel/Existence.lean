module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Defs
import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Interval
import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.TensorExact
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.StrictBuilder

/-! # Assembling abelization existence -/

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
open Ob Arr

public theorem abel (C : Sheet) :
    ∃ (D : Sheet) (_ : D.Ab) (j : C.Map D) (_ : j.Total) (_ : j.PP),
      j.Embeds ∧ j.Spans ∧ j.StrictAdd ∧ Function.Injective j.ob := by
  obtain ⟨D, d, j, t, m, e, s, ⟨w⟩⟩ := exists_book C
  exact ⟨D, d, j, t, m, e, w.spans, s, w.injective⟩

public theorem tensor (C : Sheet) [C.Tensor] [C.Rectangle] [C.FlatRects] :
    ∃ (D : Sheet) (_ : D.Ab) (_ : D.Tensor) (_ : D.Rectangle)
      (_ : D.RightExact) (j : C.Map D) (_ : j.Total) (_ : j.PP) (_ : j.Sym),
      j.Embeds ∧ j.Spans ∧ j.StrictAdd ∧ j.StrictMul ∧ j.Rect ∧
      j.FlatImage ∧ Function.Injective j.ob ∧ (C.PureRects → D.Biexact) := by
  obtain ⟨D, d, j, t, m, e, s, ⟨w⟩⟩ := exists_book C
  obtain ⟨ten,p⟩ := w.compatible_tensor
  let rex := p.rightExact
  let rect := regRectangle D
  have stamp := j.strictData p.ob_one p.arr_mul p.arr_swap
  let sym := stamp.sym
  have sm : j.StrictMul := stamp.strictMul
  refine ⟨D, d, ten, rect, rex, j, t, m, sym, e, w.spans, s, sm, ⟨?_⟩,
    p.flatImage, w.injective, p.biexact⟩
  intro X Y dx dy U V hu hv
  rw [Map.StrictMul.split_id X Y dx dy, p.cut_mul hu hv, map_id]
  exact inf_eq_left.mpr (Cut.mul_le_full (j.cut_le_full dx hu) (j.cut_le_full dy hv))

end OAI.NumberTheory.BSD.RADCOM.Sheet.Abel
