module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.PencilStrandAPI

/-!
# Additional fields in the cell calculus
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc AxK Wave Wave.Pr Screen
open scoped Matrix

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens]

variable [Shade]

class StrandMore : Prop where
  inv_near_one {σ space p} {f : Cell K} : Strung σ space f →
    Cell.Due σ space p (fun z θ x => f z θ x - 1) → 0 < p →
    Strung σ space (fun z θ x => (f z θ x)⁻¹)
  stamp_inv {σ} : Strung σ true (fun z θ x => (Lab.stamp Dress.speed.ν (Dress.g z) θ x)⁻¹)
  radius {σ space} : Strung σ space (fun _ _ x => srad x)
  radius_inv {σ space} : Strung σ space (fun _ _ x => (srad x)⁻¹)
  factor {σ space} : Strung σ space (fun _ _ x => KSph.factor (ksp x))
  factor_inv {σ space} : Strung σ space (fun _ _ x => (KSph.factor (ksp x))⁻¹)
  z_field {σ space} : Strung σ space (fun _ _ x => kZ x)

namespace Strung

alias inv_near_one := StrandMore.inv_near_one
alias stamp_inv := StrandMore.stamp_inv
alias radius := StrandMore.radius
alias radius_inv := StrandMore.radius_inv
alias factor := StrandMore.factor
alias factor_inv := StrandMore.factor_inv
alias z_field := StrandMore.z_field

end Strung

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch
