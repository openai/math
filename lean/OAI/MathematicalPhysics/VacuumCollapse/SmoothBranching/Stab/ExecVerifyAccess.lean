module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Req.Feasible
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationScope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Cable

/-!
# Access to the tuned station (execution)

Public interface for the base fields in Vq, Vs. Workload refinement is
available via `Req.Feasible.mono`. Evaluation is through the *closed*
chambers; full-extension values aren't needed. `tape` is on the
L-primitive page.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false

@[expose] public section

open Ultra Feas CPU

class TicketAccess [Cal.Device] [Cal.Program] [Bench] [Scope] [Stock] : Prop where
  u [Session] {p : Precision} {W : Work} {q : Var Req} (h : Req.Feasible p W q)
      {t : Var ℝ} {x : Var (V 3)} (ct : Comp (plan p) W t) (cx : Comp (plan p) W x)
      (hx : Here W (x ∈ Ha.ki)) :
    Comp (plan p) W (Scope.u (factory q) t x)
  v [Session] {p : Precision} {W : Work} {q : Var Req} (h : Req.Feasible p W q)
      {t : Var ℝ} {x : Var (V 3)} (ct : Comp (plan p) W t) (cx : Comp (plan p) W x)
      (hx : Here W (x ∈ Ha.ke (Scope.cap (factory q)))) :
    Comp (plan p) W (Scope.v (factory q) t x)
  rates [Session] {p : Precision} {W : Work} {q : Var Req} (h : Req.Feasible p W q) :
    Comp (plan p) W (Scope.rates (factory q))
  tape [Session] {p : Precision} {W : Work} {q : Var Req} (h : Req.Feasible p W q)
      {x : Var (V 3)} (cx : Comp (plan p) W x) :
    Comp (plan p) W (Scope.tape (factory q) x)
  xi [Session] {p : Precision} {W : Work} {q : Var Req} (h : Req.Feasible p W q)
      (n : Hy ℤ) (i : Hy ℕ) :
    Comp (plan p) W (Scope.xi (factory q) n i)
  k [Session] {p : Precision} {W : Work} {q : Var Req} (h : Req.Feasible p W q) :
    Comp (plan p) W (Scope.k (factory q))
  k_high [Session] {p : Precision} {W : Work} {q : Var Req} (h : Req.Feasible p W q) :
    Comp (plan .high) W (Scope.k (factory q))

namespace Req.Feasible
export TicketAccess (u v rates tape xi k k_high)
end Req.Feasible

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
