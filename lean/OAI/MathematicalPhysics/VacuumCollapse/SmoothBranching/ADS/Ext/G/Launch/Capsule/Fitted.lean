module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Capsule.Capsule
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Aria
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Drums.Rotor

/-!
# Choice of capsule

Reflecting proof (ADS G-end). The particular choice using
the wall reconstruction in rotor gauge.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Capsule

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Pr Screen

variable [Request] [Design] [Block] [Loom] [Aria] [Dress]

section
variable [Capsule]

def cloth (ξ : Dial) : Drums.Cloth :=
  wrap true (stone ξ 0)

class Fitted : Prop where
  lam : lam = Aria.booth.lam
  yaw : yaw = Aria.booth.yaw
  conn (ξ) : conn ξ = (Drums.rotor drum (cloth ξ)).A
  ink (ξ) : ink ξ = (Drums.rotor drum (cloth ξ)).ink
  stress (ξ) : stress ξ = Drums.cubic drum (cloth ξ)

end

/-- Capsule associated with the chart and prepayment problem. -/
@[instance_reducible]
def fitted : Capsule :=
  let tmp : Capsule := ⟨Aria.booth.lam, Aria.booth.yaw, 0, 0, 0⟩
  letI := tmp
  { tmp with
    conn := fun ξ => (Drums.rotor drum (cloth ξ)).A
    ink := fun ξ => (Drums.rotor drum (cloth ξ)).ink
    stress := fun ξ => Drums.cubic drum (cloth ξ) }

attribute [local instance] fitted in
theorem fitted_ok : Fitted :=
  ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Launch.Capsule.fitted
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Launch.Capsule.fitted_ok

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Capsule
