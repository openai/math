module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationStock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecSession

/-!
# Execution conditions on a ticket request

The numerical verification uses two precisions (see Vq, Vs).
The detuning clocks must be resolved, but the execution problem size can be
larger than that resolution would suggest. The tilt (the part fed back
through computation) only needs to be available at the desired output precision.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Req

set_option autoImplicit false
@[expose] public section

open Ultra Feas CPU

variable [Cal.Device] [Cal.Program] [Session]

/-- Availability of a station request for computation at precision `p`. -/
structure Feasible (p : Precision) (W : Work) (q : Var Req) : Prop where
  enabled : p.Enabled
  tiny : ∀ [Point], Active W → IsTiny q
  positive : ∀ [Point], Active W → Ev (0 < q.h)
  big : ∀ [Point], Active W → Ev ((model.base : ℝ)^512 * q.h ≥ 1)
  wide : ∀ [Point], Active W → Ev (∀ n, 1 ≤ 10^6 * (model.index : ℝ) * q.slip n)
  h : Comp (plan .high) W q.h
  alpha1 : Comp (plan .high) W q.alpha1
  pin : Comp (plan .high) W q.pin
  slip (n : Hy Code.Node) : Comp (plan .high) W (q.slip n)
  tilt (k : Hy Hb.TiltKey) : Comp (plan p) W (q.tilt k)

theorem Feasible.mono {p : Precision} {U W : Work} {q : Var Req}
    (h : Feasible p W q) (e : U ⊒[model] W) : Feasible p U q where
  enabled := h.enabled
  tiny a := h.tiny (a.up e)
  positive a := h.positive (a.up e)
  big a := h.big (a.up e)
  wide a := h.wide (a.up e)
  h := h.h.mono e
  alpha1 := h.alpha1.mono e
  pin := h.pin.mono e
  slip n := (h.slip n).mono e
  tilt k := (h.tilt k).mono e

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Req
