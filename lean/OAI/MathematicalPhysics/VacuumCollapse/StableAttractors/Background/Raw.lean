module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.SecondERaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Render.Production

-- internal

/-!
# Rendering theorem: from raw data to controlled station

The main export of rendering, with the manufacturing details not
exposed here. See `Production` for the last steps.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.Raw

set_option autoImplicit false

/-- Rendering with control (our counterpart to [V] G, for
a single station and untwisted control). -/
theorem render {c : Source.Config} [c.Ready] {b : Background} (h : b.Raw c) :
    ∃ S : Station c, S.Good ∧ S.Enhanced ∧ S.Controlled := /-impl-/ by
  obtain ⟨F, rfl, _⟩ := Render.Factory.produce h
  exact F.render

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Background.Raw
