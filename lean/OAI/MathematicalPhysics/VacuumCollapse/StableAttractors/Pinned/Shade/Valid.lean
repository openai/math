module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.South
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Sink -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Excision -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Mirage.Broadcast

-- internal

/-!
# Spectral exclusion near the poles [V M5–6]
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Shade.Valid

set_option autoImplicit false

public section
noncomputable section

open Set Filter Topology

open Aug Focus Cyl Ray

variable {c : Source.Config} {j : Job c} {v : j.Venue}
  [c.Ready] {K : Scale} {p : ℋ (Play c)} {D : Shade j K p}
  {S : Orbit} (hs : NorthSouth (j.root.G .inner) j.root.L (j.root.H .inner)
    j.root.mark.orbit S)

include hs in
/-- An accumulating sink would lead to a contracting-packet contradiction;
thus some sink event has a neighborhood free of activity. -/
theorem sink (h : D.Valid v) (ha : ∀ x ∈ clean j, D.Active x → j.root.airGap x = 0) :
    ∃ t : ℝ, ∀ᶠ x in 𝓝 (south j S t), ¬ D.Active x := /-impl-/
  Sink.exclusion h ha hs

/-- There must be activity somewhere (away from the source).
Otherwise an exact source obstruction could be extracted. -/
theorem point (h : D.Valid v) : ∃ x, D.Active x := /-impl-/ by
  by_contra! dark
  exact Mirage.no_excision h (Excision.excise h dark)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Shade.Valid
