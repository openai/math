module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationBench
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Page.StabPage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabHaBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.He.Damp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.FrameRates

/-!
# Station observations

Frequently used fields of stations, independent of the exact hardware
payload.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false
@[expose] public section

class Scope [Bench] where
  P : Station → ℝ
  scene : Station → Ha.Scene
  damp : Station → He.Damp
  k : Station → ℝ
  rates : Station → Frame.Rates
  tape : Station → Page
  u : Station → Ground (EAlg.Ten ℝ)
  cap : Station → ℝ
  east : Station → Ha.Setup
  xi : Station → Ha.Slots ℝ
  v : Station → Ground (EAlg.Ten ℝ)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
