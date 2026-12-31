module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Arena
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Warp

/-!
# Centered exterior, comparison near the seed

Convergence on the central scale to the fixed blend of the Schwarzschild
charts. In particular to the isotropic model near the initial hypersurface,
and compatible with warping from the `Static` chart on either side.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra
open scoped ContDiff Matrix.Norms.Elementwise

class ArenaSeedAPI [Request] [Design] [Scene] [Arenas] : Prop where
  limit (dir : Pol) {p : V 4} (hr : 12000 < rad (sp p)) :
    TendsCAt ∞ uf (fun _ => arena.corePhy (.seed dir)) seedStatic p

  initial {x : V 3} (hr : 12000 < rad x) :
    TendsCAt ∞ uf (fun _ => Canvas.phys m (Canvas.dilate m arena.seed))
      (Static.iso 1) (tx 0 x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align
