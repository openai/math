module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Seal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Mild.Mild
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Macro -- internal
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Mild.Mild

-- internal

/-!
# Additional properties of registered charts
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt

set_option autoImplicit false

public section
noncomputable section

/-- For fields with profile estimates we get the slow bound through the host
chart (on the host part) and an envelope through the actual chart (on the
whole field). At any negligible displacement from the host image of any
off-shutter point (of deck domain), the raw field and host part agree;
useful for local smoothing. -/
theorem transfer [Epoch] {d : ℋ Deck}
    (h : (∃ l, Registered .interior l d) ∨ Mild.Registered d) :
    Transfers d := /-impl-/ by
  rcases h with ⟨l, h⟩ | h
  · exact h.2 rfl
  · exact h

/-- Strong regions of a real crossing are tied to an ideal bend. -/
theorem Registered.pins [Epoch] {R : Region} {l : ℋ Ruling} {d : ℋ Deck}
    (h : Registered R l d) : Pins R l d := /-impl-/
  h.1

theorem registered_iff [Epoch] (R : Region) (l : ℋ Ruling) (d : ℋ Deck) :
    Registered R l d ↔ Pins R l d ∧ (R = .interior → Transfers d) := /-impl-/
  Iff.rfl

theorem Mild.registered_iff [Epoch] (d : ℋ Deck) :
    Mild.Registered d ↔ Transfers d := /-impl-/
  Iff.rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt
