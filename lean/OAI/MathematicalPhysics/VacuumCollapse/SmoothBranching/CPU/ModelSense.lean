module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Update
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Code.CPUModelSlots
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Paint

/-!
# Calibration of dark wires

A criterion on the compiled instruction, for the Writer (Co, Ve).
Every coefficient form has a leading signal. It is the ordinary
signal times a scalar recording an optical action derivative, at
the intended sensing time. We measure error as usual in both charts.

The input to the instruction and sensor is the normalized and
localized reader. We calibrate on a whole test ball; thus the
effect also transfers to formal polynomial derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Code Cal Param Pass

namespace Spec

/-- Echo index after this many passages. -/
def echo [Device] : Hy (Wire → ℤ → ℕ → ℕ → ℤ) :=
  fun w i y n => i + n * (cal.slip (w.src.nextY y) : ℤ)

class CabinetSense [Built] [Device] [Schedule] [Shapes] [Pilot] [Cabinet] [Annual] [Paint] :
    Prop where
  sense [Scale] {w : Hy Wire} {i : Hy ℤ} {y : Hy ℕ} :
    Send w i y → Ev (layout.sensed w.dst = true) →
    ∀ {m : Hy Fld}, ReadCost (0.4 * ι) m →
      TableOK (trainK w.dst) (1.8 * ι)
        (instr i w m -
          (Complex.ofReal (cal.h (w.src.nextY y) ^ ι) * (Complex.I * ratio *
            Paint.sensor (actual (cal.label i)) w.dst.gate
              (echo w i y (layout.testSlot w + 1)) m))
          • lead i (arrive w i y) w)

end Spec

open Spec

namespace Job
open scoped FilterAll

variable [Built] [Device] [WriterMap] [WriterOK]
variable [Schedule] [ScheduleOK] [Scale] {k : Hy ℤ} {l : Hy Lane}

theorem echo_test (h : Job k l) (a : Hy (Fin 4)) :
    Ev (echo (jobWire k l a) (cal.ending k l) (cal.yearOfStack k)
      (layout.testSlot (jobWire k l a) + 1) = cal.sense k l) :=
  filter_all _ => by
    let w := jobWire k l a
    let y := cal.yearOfStack k
    have hy : w.src.nextY y = y := by unfold Gate.nextY; rw [¡(h.src_ordinary a)]; rfl
    have ht : layout.tailLen w.dst = layout.ampLen + 1 + Lane.delay cal.r l := by
      rw [¡(h.dst a)]
      exact (¡WriterOK.valid).tailLen _ ¡h.pen_mem _
    have hn : layout.len w = layout.testSlot w + 1 + Lane.delay cal.r l := by
      rw [Circuit.len, ht, Layout.testSlot]
      simp only [add_assoc]
    have arr : cal.write k = arrive w (cal.ending k l) y := ¡(h.receives a).at_arrival
    show echo w _ y _ = _
    rw [echo, Calendar.sense, arr, arrive, hn, hy]
    symm
    rw [Int.natCast_add, add_mul, ← add_assoc]
    exact add_sub_cancel_right _ _

end Job

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
