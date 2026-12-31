module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonCcKick
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodeWireExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Bridge.Defs

/-!
# Quartic kick: write rules

Cf. Cc4 and Cs. Output is emitted in a real TT axis.
Here we measure it by the low problem projection at the
marker, with destination-stack packet origin. Thus
we allow a common orthogonal change of coordinates across
all the lanes of a stack. The complex scalar for each
lane can still be feasibly computed at a write.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false
@[expose] public section
noncomputable section

open Ultra Feas Param Stab EAlg
open scoped Matrix

class Axis where
  coef : Hy (ℤ → Lane → ℂ)

class AxisOK [Cal.Device] [Bench] [Stock] [Scope] [Flags] [Colors] [Ribbons]
    [WriterMap] [Annual] [Axis] [Bridge.RedRead] [Low.Playback] : Prop where
  bound [Scale] {i : Hy ℤ} {l : Hy Lane} : Job i l →
    ‖Axis.coef i l‖ ≐[Budget.level YY] 1
  comp [Session] {W : Work} {i : Var ℤ} {b : Hy Bool} {k : Hy ℕ} :
    WriteHere W i b k → ∀ {l : Hy Lane}, Ev (l ∈ lanes laneN laneR) →
      Comp (plan .low) W (Axis.coef i l)
  write [Scale] {i : Hy ℤ} : AliveStack i →
    ∃ U : Hy (Mat 2 2), Ev (Uᵀ * U = 1) ∧
      ∀ {l : Hy Lane}, Job i l →
      Ev (let s := cal.labelStack i
          let g := jobGate i l
          let t := Ribbons.mark g (cal.write i) 0
          ∀ (v : Fin 4 → Ten ℂ) (z : Fin 4 → ℂ),
          (∀ j, (inFlag (ticket s) g j).good *ᵥ v j = v j) →
          (∀ j, (inFlag (ticket s) g j).see *ᵥ v j = ![z j, 0]) →
          let y := Quad.kick (ticket s) g (signSlots v)
          (Bridge.proj s (Low.origin i) t).map Complex.ofReal *ᵥ y =
            (Axis.coef i l * Spec.quad z) • (fun a => (U a l.a : ℂ)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
