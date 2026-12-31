module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveWGeoPrismLoopAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Read
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreBridge

/-!
# Optical readings on the marked rays

In fitted data lifting the indicated wave and speed, we read delay
exactly on the north-marked family. We can also read the
momentum velocity, corrected for the position drift on the sphere.
This step is available even before the sensor estimate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false

public section

open Ultra ZoomCalc Wave Wave.WStable Ray

variable [Request] [Design] [Block] [Loom] [SecMetric] [OptNorm]

class StarTheory : Prop where
  read {v : Boat} {plate : Tray} {p : ℝ} (hv : v.Port plate false p)
      (θ : Phase) {prism : Hy Prism} (hp : Ev prism.Ready)
      (hd : Reads v.speed.d0 prism.d0) (ho : Reads v.speed.Ω prism.ω)
      (hw : Pack.RapLift (v.wave θ) prism.wave)
      {n : KS2} {q : Hy (V 3)} (hq : Ev (rad q = 1)) (hn : Reads n.val q) :
    Reads (flash v θ n) (prism.action 0 (1, q) / (4 * qOpt)) ∧
    ∀ u : Hy ℝ, Reads (v.grid.u 0) u → Reads (windRead v θ n)
      ((u / (4 * qOpt)) • ((prism.velocity 0 (1, q)).2 - cross3 (imQ (prism.velocity 0 (1, q)).1) q))

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo
