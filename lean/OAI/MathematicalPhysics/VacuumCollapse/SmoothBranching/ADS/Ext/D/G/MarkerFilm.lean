module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue.Credible
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Office
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Crown.Display

/-!
# Making real versions of the transition packets

* `Mirror`: a real recipe for the inputs to an exterior solve when
  using transition packets in the ordinary epochs.
* `Display`: renders correctly in the sense needed by the Crown renderer.
  In particular the mirrored Solve operators run the pilot (at any
  port), and all seats' seeds are rendered.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc

variable [Request] [Design] [Forecast] [E.Size]

class Mirror where
  mirror (m : Menu) (h : Hall ℝ) (y : Almanac ℝ) (t z : ℝ) :
    Crown.SingleR (dim m) seats

variable [Office]

structure Issue.Shows [Zoom] (i : Issue) (t z : K)
    (r : Hy (Crown.SingleR (dim i.menu) seats)) : Prop where
  pilot (Ω) : (Office.pilot i).Runs Ω r.pipe
  seed (j) : Models ((Office.single i t z).seed j) (r.seed j)

variable [Mirror]

class Display : Prop where
  shows [Zoom] {i : Issue} {t z} {tr zr : Hy ℝ} :
    i.Credible → Reads t tr → Reads z zr →
    i.Shows t z (Mirror.mirror i.menu i.h₀ i.y₀ tr zr)

namespace Issue.Credible
export Display (shows)
end Issue.Credible

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
