module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Page.StabPageApprox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Req.Feasible
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationScope

/-!
# Reel for detuned tape

At detuned stations the L-primitive tape belongs exactly to a finite
span of simple profiles. Here finiteness is at ticket level (the stage
of advice available to the program). The coefficients needn't be simple;
they can be recovered to the required precision.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra Param CPU Feas

/-- Access to tape in the span chosen during detuning. -/
class Reel where
  prof : Hy (ℕ → Page)
  len : Hy ℕ
  mix : Hy (Req → ℕ → ℝ)

variable [Cal.Device] [Cal.Program] [Reel]

class ReelOK [Bench] [Scope] [Stock] [Page.Alphabet] : Prop where
  std_len : Std TicketLvl Reel.len
  std_prof : Std TicketLvl Reel.prof
  band {i : Hy ℕ} : Ev (i < Reel.len) →
    Ev (Page.Simple (Reel.prof i) ∧
        (∃ R, 0 < R ∧ Page.In R (Reel.prof i)) ∧
        (∃ B, 0 < B ∧ Page.Band B (Reel.prof i)))
  tape {q : Hy Req} : IsLate q →
    Ev (Scope.tape (factory q) =
      ∑ i ∈ Finset.range Reel.len, Reel.mix q i • Reel.prof i)
  bound {q : Hy Req} {i : Hy ℕ} :
    IsLate q → Ev (i < Reel.len) → Reel.mix q i ≲[Budget.level TicketLvl] 1

class ReelExec : Prop where
  comp [Session] {p : Precision} {W : Work} {q : Var Req} {i : Hy ℕ} :
    Req.Feasible p W q → (∀ [Point], Active W → IsLate q) →
    Ev (i < Reel.len) → Comp (plan p) W (Reel.mix q i)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
