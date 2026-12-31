module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveTrace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Map.Delay

/-!
# Aligning after diagonalization

Properties of the exact exterior used for alignment after the final
diagonalization. These include an all-time marking, and an expansion
on intermediate annuli with the mass term separated out. Time here
is reversed (to the physical past) but not yet shifted.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open Canvas Ultra
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

variable [Request] [Design] [Scene]

class OuterAfterAPI [Outer] [Wave.Trace] : Prop where
  delay : Align.Map.Delay.Input (rev Outer.g) Wave.Trace.fill Outer.mass
  aligned : Ev (Outer.twist.Aligned (rev Outer.g))
  twist_close {x : Hy ℝ} : Ev (|x| ≤ 0.65) →
    AllJetAt .base (M ^ (0.435 : ℝ)) (Outer.twist.clock - id) x ∧
    AllJetAt .base (M ^ (0.435 : ℝ)) (fun y => Outer.twist.rot y - 1) x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G
