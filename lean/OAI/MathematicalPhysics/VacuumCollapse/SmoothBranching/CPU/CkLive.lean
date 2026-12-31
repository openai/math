module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CkSignals

/-!
# The logic map to be solved

Cf. Ck4, Cm6. This map uses the actual PDE solver with a proposed
signal state, and samples new signals from the resulting field.
A fixed point (to all orders in the cost sense) amounts to correct
feedback, without which the solution need not satisfy the PDE.

`LiveOK` allows us to work on solving that equation without touching
the specifics of the PDE solver: the unknown map is close to an
explicit quartic and is regular on paths.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Param

variable [Clock]

class LiveOK [Servo] [Signals] [LiveGate] : Prop where
  /-- Compare with the quartic at the soft displacement. -/
  error {R f : Hy Fld} {w : Hy Terms} :
    Force A R → Ch 1 (10 * (S : ℝ)) f → SignalBall 0 w →
    SignalBall (10 * (A : ℝ)) (live R f w - qOut (low b0 (sw R)) .logic w)
  path [Scale] {c : Hy ℝ} {R f : Hy (ℝ → Fld)} {w : Hy (ℝ → Terms)} :
    Alive c →
    (∀ t : Hy ℝ, Lim t → Force A (R t) ∧ Ch 1 (10 * (S : ℝ)) (f t) ∧ SignalBall 0 (w t)) →
    ChPath c R → ChPath c f → SignalPath c w →
    SignalPath c (fun t => live (R t) (f t) (w t))

structure Settled [LiveGate] (settle : Hy (Fld → Fld → Terms)) : Prop where
  ball {R f : Hy Fld} :
    Force A R → Ch 1 (10 * (S : ℝ)) f →
    SignalBall 0 (settle R f)
  fixed {R f : Hy Fld} :
    Force A R → Ch 1 (10 * (S : ℝ)) f →
    ∀ d : Hy ℝ, Std YY d → SignalBall d (live R f (settle R f) - settle R f)
  path [Scale] {c : Hy ℝ} {R f : Hy (ℝ → Fld)} :
    Alive c →
    (∀ t : Hy ℝ, Lim t → Force A (R t) ∧ Ch 1 (10 * (S : ℝ)) (f t)) →
    ChPath c R → ChPath c f →
    SignalPath c (fun t => settle (R t) (f t))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
