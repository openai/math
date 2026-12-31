module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Pass
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailHistory
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Pitch -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.WKB

-- internal

/-!
# WKB launch on a wedge deck

Statement of the rule for use at a station itself ([V] I2), as
opposed to on the varying backgrounds of [V] M3–4.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Ride.Pass

set_option autoImplicit false

open Set Wedge

/-- Approximate solution for the localized spacetime plane wave forcing.
Retarded solution of wave equation, or, for ordinary passages,
advanced solution for the transposed equation. -/
public theorem sends {c : Source.Config} [c.Ready] {s : Station c} {D : Drum}
    {K : Scale} {R : Ride} {r : Burst} {area : Set (X 4)} {cross transpose : Bool}
    (h : R.Pass K (s.deckPlay D) D r area cross)
    (hd : s.Deck D) (hr : r.Fast K) (ht : transpose = true → cross = false) :
    ∃ u : ℋ Field, R.Sends K area univ (eqn (s.deckPlay D)) r transpose (level c cross) u := /-impl-/
  (h.scored hd ht).sends hr

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Ride.Pass
