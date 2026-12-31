module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Req.Feasible
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationDisplay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalParamTurf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabSeamDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Weyl.Turn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Cable
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground.StabRegDefs

/-!
# Execution for pulses

The verification problem of Vq, Vs includes linearized impulses: a tape
word varied at a single cycle, or external forcing. For coherence we allow a
whole forcing profile, bounded in a high norm. We only assert this part in full
mode; thus no computability assumption is needed on the profile held fixed
across the workload.

For tape pulses we formulate the result just for basis monomials, page zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Param Feas CPU EAlg Weyl
open scoped FastInstances Weyl.Fast

def pageKick (m : Mono) (i j : Fin 2) (θ : Turf) (p : Page) : Drive :=
  Drive.signal (Pi.single 0 ((WOp.single m (Matrix.single i j 1)).turn θ.L p))

structure ResponseExec [Session] (p : Precision) (W : Work)
    (r : Vars (Song turf)) : Prop where
  u {t : Var ℝ} {x : Var (V 3)} (ct : Comp (plan p) W t) (cx : Comp (plan p) W x)
      (hx : Here W (x ∈ Ha.ki)) :
    Comp (plan p) W (r.u t x)
  slots {t : Var ℝ} (ct : Comp (plan p) W t) : Comp (plan p) W (r.slots t)

def LocalForce (θ : Turf) (f : Ground (Ten ℝ)) (C : ℝ) : Prop :=
  f.Per Set.univ ∧ Ground.Iso (θ.S + 2 * θ.B) Set.univ f C ∧
    ∀ t, C < |t| → f t = 0

variable [Cal.Device] [Cal.Program] [Bench] [Scope] [Venue] [Display] [Stock] [Tracks]

class TicketKick : Prop where
  pulse [Session] {p : Precision} {W : Work} {q : Var Req}
    (h : Req.Feasible p W q) (m : Hy Mono) (hm : Ev (m.depth ≤ turf.B)) (i j : Hy (Fin 2)) :
    ResponseExec p W ((view (factory q) turf).response
      (pageKick m i j turf (Scope.tape (factory q))))
  force [Session] {p : Precision} {W : Work} {q : Var Req}
    (h : Req.Feasible p W q) (full : model.Full)
    (f : Hy (Ground (Ten ℝ))) {C : Hy ℝ} (hc : Std YY C) (hf : Ev (LocalForce turf f C)) :
    ResponseExec p W ((view (factory q) turf).response (Drive.accel f))

namespace Req.Feasible
export TicketKick (pulse force)
end Req.Feasible

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
