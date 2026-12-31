module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Pigment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.TrialExec

/-!
# Execution of the mark formulas

FEAS interface. Reader workload in absolute coordinates relative to
an input echo. The echo need not itself be computable.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass

set_option autoImplicit false
@[expose] public section

noncomputable section

open Ultra Feas Cal Param
open scoped Matrix.Norms.Elementwise

class InkExec [Cal.Device] [Cal.Program] [Built] [Ink] : Prop where
  jet [Session] {p : Precision} {W : Work} {t : Var Trial} {h : Hy Span} :
    Trial.Feasible p W t →
    (∀ [Point], Active W → InkSlot t h) →
      ∀ {i : Var ℤ} {m : Var Fld}, ReadExec p W (cal.time i) m →
        ∀ {s : Hy (Multiset Arg)}, Ev (s.card ≤ inkDepth) →
          Comp (plan p) W (Ink.jet t h i m s)

class PigmentExec [Cal.Device] [Cal.Program] [Built] [Pigment] : Prop where
  raw [Session] {p : Precision} {W : Work} {t : Var Trial} {h : Hy Span} :
    Trial.Feasible p W t →
    (∀ [Point], Active W → InkSlot t h) →
      ∀ {w : Var Aim}, Comp (plan p) W w →
      (∀ [Point], Active W → ‖w‖ ≺[Budget.level YY] 1) →
        Comp (plan p) W (Pigment.raw t h w)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass
