module

public import OAI.NumberTheory.BSD.C15.Drop.Sale
public import OAI.NumberTheory.BSD.C06.Lex.Length
import OAI.NumberTheory.BSD.C15.Mixed.Weight

/-! Uniform origin flag from the unary packet length formula. -/

namespace OAI.NumberTheory.BSD.Mixed
open ShaFiniteness Stage Obj HeckeWeil.AR Horiz
open scoped HeckeWeil.AR.DualLen

public theorem sale_api [LexLength] [ShortAPI] [MulAPI] [TorsAPI] [PureAPI] [PlainAPI] :
    Sale where
  origin_ramp {X S} F {x} hx c {w} hw := by
    have vol : (F.obj (x.line c w)).fiber.vol = w := F.rank_line hx c hw
    refine ⟨vol, (fun _ _ h => F.J_mono h), fun t => ?_⟩
    rcases le_total 0 t with ht|ht
    · have e := F.len_J_unary (hx.unary c w) 0 hw ht
      rw [DCut.len_def, vol] at e
      rw [Bank.origin, max_eq_left ht]
      rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_iff_eq_add] at e
      rw [← e, sub_inf, sub_self, max_comm]
    · rw [Bank.origin, F.J_nonpos ht]
      simpa [max_eq_right ht, max_eq_left (Rat.cast_nonneg.mpr hw)] using vol

end OAI.NumberTheory.BSD.Mixed
