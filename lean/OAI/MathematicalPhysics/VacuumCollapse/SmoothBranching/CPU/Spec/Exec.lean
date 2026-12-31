module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Cabinet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeTiming
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeCalendarWork
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.CoreExec

/-!
# Executability of instructions

For decoder coefficients and printing; see Ve (also Vn).
Everything coordinates to the plate and time of the sending event.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec

set_option autoImplicit false

@[expose] public section

open Ultra Param Code Cal Feas

class CabinetExec [Built] [Device] [Schedule] [Cabinet] : Prop where
  comp [Session] {W : Work} {i : Var ℤ} {w : Hy Wire} {y : Var ℕ} :
    YearHere W y → PlateHere W (cal.label i) →
    (∀ [Point], Active W → Send w i y) →
    ∀ {m : Var Fld}, ReadExec .low W (cal.time i) m →
    ∀ (c : Hy Chan) (a : Hy Input) (g : Hy Powers),
      MaskExec .low W (instr i w m c a g)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec
