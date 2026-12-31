module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.AlmanacLoader
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabAlmanacLabel

/-!
# Further certificates for ordinary profiles

Interface for using the results with high wedge regularity theory.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Ha Gear Ultra
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

class HomeAPI [Cusp.Engine] [Climate] : Prop where
  medium {θ : Turf} {τ : Take θ} {σ : Hy (Take θ)} (h : τ.Home σ) (p : Props) :
    He.Medium .base τ.P (τ.mach p).w (σ.mach p).w
  weather {θ : Turf} {τ : Take θ} {σ : Hy (Take θ)} (h : τ.Home σ)
      {r : Rack} (hm : τ.Mellow r)
      {k : Hy ℝ} (ha : Ev (r.Admit θ τ.P k σ.I)) :
    Weather θ τ.P τ.rates.κ τ.red τ.I r k σ.I
  rotates {θ : Turf} {τ : Take θ} (h : τ.Live 500000)
      {p : Props} (hr : Ready p.γ ki τ.u) :
    Rotates τ.P ki τ.I (τ.mach p).w
  label {θ : Turf} {τ : Take θ} (h : τ.Live 500000) :
    Label τ.scene τ.P 500000 τ.u
  resemble {θ : Turf} {τ : Take θ} {σ : Hy (Take θ)} (h : τ.Home σ) :
    τ.scene.Resemble 500000 σ.scene

namespace Take.Home
export HomeAPI (medium weather resemble)
end Take.Home

namespace Take.Live
export HomeAPI (rotates label)
end Take.Live

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab
