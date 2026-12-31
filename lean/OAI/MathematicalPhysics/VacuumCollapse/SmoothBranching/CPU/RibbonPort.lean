module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonAxis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationDisplay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalParamTurf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.Reduced.Reduced

/-!
# Low problem projection in instantaneous coordinates

The bridge reads a low projection at the write marker. Here we
relate it to the TT reading in the instantaneous screen from
the aligning frame, before changing origin.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false
@[expose] public section

open Ultra Feas Param Stab EAlg
open scoped Matrix

class Port where
  density : Hy (ℤ → Lane → ℝ)

class PortOK [Cal.Device] [Bench] [Stock] [Scope] [Display] [Ribbons]
    [WriterMap] [Annual] [Port] [Bridge.RedRead] : Prop where
  bound [Scale] {i : Hy ℤ} {l : Hy Lane} : Job i l →
    Port.density i l ≐[Budget.level YY] 1
  comp [Session] {W : Work} {i : Var ℤ} {b : Hy Bool} {k : Hy ℕ} :
    WriteHere W i b k → ∀ {l : Hy Lane}, Ev (l ∈ lanes laneN laneR) →
      Comp (plan .low) W (Port.density i l)
  see [Scale] {i : Hy ℤ} {l : Hy Lane} : Job i l →
    Ev (let s := cal.labelStack i
        let t := Ribbons.mark (jobGate i l) (cal.write i) 0
        let slot := (Display.slots (ticket s) turf t).frame
        let u := (Scope.u (ticket s)).uncurry (slot.pt t)
        let G := mat (Reduced.body u)
        ∀ v, Reduced.sC u (Bichar.wav G slot.ray.2) *ᵥ v = 0 →
          Bridge.RedRead.slow s t *ᵥ v =
            Port.density i l • ((screen (slot.screen G) * Reduced.lift u) *ᵥ v))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
