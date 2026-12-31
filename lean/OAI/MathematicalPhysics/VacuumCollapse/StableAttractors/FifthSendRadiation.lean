module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendBrushKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendRasterKit

-- begin internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOKAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendAfterglow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendFlashAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendPatch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Send.Watermark
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistSlideProof
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTuneProbeAPI

-- end internal

/-!
# Radiation kits

Local ideal spots on the installed layout. Upstream of deciding
particular spot programs or feedback policies.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

-- begin internal
-- Shared with the installers in Transmit.

section
namespace Fifth.Send
open scoped Tactic.Generic
open Ep

theorem glass : Usually Glass := by
  generic e =>
    have : ProbeGeometry := demand% probeGeometry
    exact ⟨demand% beamOK, demand% flashKit,
      demand% slideKit, demand% afterglow, demand% patchKit, demand% dabKit,
      this.toPhoto⟩

end Fifth.Send
end

-- end internal

public section
namespace Ep

theorem brushKit : Usually BrushKit := /-impl-/
  open Fifth.Send in glass.mono fun _ => water_brush

theorem gleamKit : Usually GleamKit := /-impl-/
  open Fifth.Send in glass.mono fun _ => water_gleam

theorem rasterKit : Usually RasterKit := /-impl-/
  open Fifth.Send in glass.mono fun _ => water_raster

end Ep

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
