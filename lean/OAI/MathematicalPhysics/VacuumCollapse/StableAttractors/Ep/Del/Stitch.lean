module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Del.StitchDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Del.StitchProof -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPDEKit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.ScreenAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthSendRadiation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInkAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneProbeAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeRimsAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdWedgeReadPatch

-- internal

/-!
# Stitching theorem for displacement wave assembly

Shared by P and Q; `stitch` proves all the construction rules of `Stitch`.
See `Fifth.Delivery.StitchProof` (proof).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Del

set_option autoImplicit false
noncomputable section
open scoped Price Tactic.Generic

-- begin internal

open scoped Accelerate FastAdditive in
open Fifth in
theorem port : Usually Port := by
  generic e =>
    have : PDEKit := demand% pdeKit
    have h := demand% rims
    have : Ladder := demand% ladder
    have : ProbeGeometry := demand% probeGeometry
    have : ScreenKit := demand% screenKit
    obtain ⟨_, -, hw⟩ := demand% ink_good
    have sub := h.work_sub (by norm_num : (35 : ℝ) ≤ 55)
    exact {
      rim := h
      temp := fun hv x hx => (PDEKit.actual hv.lf).2 x (sub x hx).1
      bounds := fun hv => ((((PDEKit.actual hv.lf).1.restrict sub).widen
        (by price only)).grow (by price only))
      time := hw.mono fun h => h.window
    }

-- end internal

/-- Stitching, summation and tiling, generically in the epoch parameters. -/
public theorem stitch : Usually Stitch := /-impl-/ by
  open Fifth in
  generic e =>
    have : Port := demand% port
    have : RasterKit := demand% rasterKit
    exact stitched ((demand% work_readPatch).mono fun h => h 30 (levN 30))

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Del
