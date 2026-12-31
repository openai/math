module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Pilot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonTicket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Annual

/-!
# Embedding at write terminals

At a write terminal the embedding vector is exactly flag-good, with
a prescribed TT value. The flag here is that of the *actual* ticket.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec

set_option autoImplicit false

@[expose] public section

open Ultra Code Cal Stab Matrix Param

class PilotFlag [Bench] [Stock] [Annual] [Built] [Device] [Flags] [Pilot] : Prop where
  write [Scale] {i : Hy ℤ} {t : Hy Terminal} : AliveCycle i →
    Ev (t ∈ layout.terms ∧ t.gate.kind = .write) →
    Ev (∃ y, t.gate.bank = Calendar.bank y ∧ cal.active y i) →
      Ev (let f := Flags.flag (ticket (cal.label i)) (.arm (.into t))
          f.good *ᵥ tagVec i t = tagVec i t ∧
          f.see *ᵥ tagVec i t = ![↑boost, 0])

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec
