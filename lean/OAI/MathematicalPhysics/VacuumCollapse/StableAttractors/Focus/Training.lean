module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Device
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Output
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Catch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Formal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Bake.FinishBond

-- internal

/-!
# The stabilization packet train ([V] K)

All-orders approximate construction, with pinned linear response for
retarded targets of subpower growth.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

variable {c : Source.Config} {j : Job c} {v : j.Venue}

public theorem training [c.Ready] (order : j.order = 1) (hg : Ground j)
    (sound : v.Sound) (seams : v.Seams)
    (hc : j.root.Catch j.box)
    {K : Scale} {u : ℋ (Harp j)} (hu : Controller v K u) :
    ∃ p, Output j K p := /-impl-/ by
  obtain ⟨w, hw⟩ := train_formal order hg sound seams hc hu
  have train : Bake.Train v K u w := ⟨hg, sound, seams, by omega, hu.harp, hw, fun _ => hu⟩
  obtain ⟨p, d⟩ := train.finish
  exact ⟨p, train.output d⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus
