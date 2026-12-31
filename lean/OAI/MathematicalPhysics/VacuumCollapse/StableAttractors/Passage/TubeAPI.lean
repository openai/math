module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Tube
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.ThirdWedgeWinds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTransmitGeometry
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondSoft
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.SiteAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondPassageAimEnd -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.WideTube

-- internal

/-!
# Obtaining a flight tube (Passage.3, Kit.2)

The interface for the tube construction, combining:
* `has_lanes` — ruling directions that work throughout a region;
* `create_site` — placement of site and district given these lanes;
* `Tube.wide`, `Print.wide` — the data also work on wide metrics.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage

set_option autoImplicit false

public section
noncomputable section

open Set

open Cyl

/-- The design (including all numerical constants) is chosen first,
then works on a soft neighborhood. The latter allows changing the period,
not the rates; useful with repetition. We give the geometry also in the
global wide extension for flow estimates. -/
theorem exists_tube {c : Source.Config}
    (tiny : c.α < 1 / (10^9 * c.M)) {S : Station c}
    (hs : S.Winds) (esc : Escape c.count S.G S.H S.mark.ray)
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : Design) (δ : ℝ), 0 < δ ∧ d.time = t ∧ d.τ < ε ∧ d.near < ε ∧
      d.district.Periodic S.L ∧
      ∀ T : Station c, T.Winds → Station.soft δ S T →
      Tube c.count T.G T.H T.zoom d ∧
      Tube c.count T.wide T.H T.wideZoom d ∧
      ∃ p w, Print (T.G .inner) T.zoom d p w ∧ Print (T.wide .inner) T.wideZoom d p w := /-impl-/ by
  obtain ⟨d, δ, hδ, ht, hτ, hn, hper, h⟩ :=
    create_site tiny hs (has_lanes tiny hs esc) t hε
  refine ⟨d, δ, hδ, ht, hτ, hn, hper, fun T hw hsoft => ?_⟩
  obtain ⟨hx, p, w, hp⟩ := h T hw hsoft
  exact ⟨hx, hx.wide hw, p, w, hp, hp.wide hw hx⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage
