module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ScalarAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Front.Good.FrontComplete
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.FrontEx
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.BoxValid.Loss
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Offset.TailHelpers

/-!
# Scalar offset completion proof
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open scoped Ac
open Arith

variable {R : Arith}

open Spindle

theorem ScalarOffset.proved : ScalarOffset where
  good {R s P r} h hp := by
    obtain ⟨f,hf⟩ := exists_front h hp (h.tailSharp hp)
    refine s.parts_good P r ⟨f.out, hf.complete ?_⟩
    intro p a b B w hw
    rw [Offset.range_sp (A := f.S B w) (B := s.X w) (hf.ev_sat hw) hp,
      hf.evG B (Spindle.width hw)]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
