module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Tip
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Inlet
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Indix.SecondTailBorel -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Good.SecondStationAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondSourceWeight

-- internal

/-!
# Indicial inversion on tip tails

For [V] H2 in the conormal-remainder approach.
Here specializing the general machinery in `Borel` via the
operator forms.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Deck

set_option autoImplicit false

open scoped Price
open Wedge Tail Aug ER PBH

variable {c : Source.Config} [c.Ready] {s : Station c} {D : Drum}
variable (deck : s.Deck D)
include deck

-- begin internal

private theorem tip_orders : D.Sound ∧ 0 < s.L ∧ 0 < c.α / 10 ∧
    s.v.κ * Source.m s.v < (order c - 1) * D.b.κ ∧ 0 < (Source.m s.v - 5) * D.b.κ := by
  obtain ⟨δ, h⟩ := deck.nest.sturdy
  have ha := c.α_pos
  refine ⟨h.toSound, deck.good.bg.geometry.geo.pos, by positivity, ?_⟩
  have g := deck.good.source
  have hr : |s.v.s - (c.r + 1/2 : ℝ)| < 1/10 := deck.good.bg.geometry.rates
  rw [deck.nest.rates]
  unfold order
  price only [hr, g.pos, g.m_bounds, g.deep_α, g.κs, g.small]

-- end internal

/-- Wave solver at high order up to flat defect.
(In fact we get order `order c - 1`.) -/
theorem borel {z : ℂ} (hz : 1 ≤ ‖z‖) {f : Bool → TenF} (hf : Echo D s.L z f)
    (hc : ∀ i, Polite D (f i)) (hb : ∀ i, Under D (f i) 0)
    (hd : ∀ i, Deep D (order c - 2) (f i)) :
    ∃ h, Echo D s.L z h ∧ ∀ i, Polite D (h i) ∧ Under D (h i) 0 ∧
      Deep D (order c - 3) (h i) ∧ ∀ b, Deep D b (f i - wave s (h i)) := /-impl-/ by
  obtain ⟨cross, R, form⟩ := deck.wave_form
  obtain ⟨hs, hL, ha, hw, _⟩ := tip_orders deck
  let S : Indix.Setup D (Ten ℝ) :=
    ⟨hs, s.L, c.α / 10, z, hL, ha, hz, wave s, cross, R, _, form⟩
  have h : S.Seed f := ⟨hc, hf, hb⟩
  have hw' : S.High (order c - 1) := hw
  have hg : S.Global (order c - 1 - 1) f := by
    rw [show order c - 1 - 1 = order c - 2 by ring]
    exact h.global hd
  obtain ⟨u, hu, hflat⟩ := S.borel hw' hg
  exact ⟨u, hu.echo, fun i => ⟨hu.polite i, hu.under i,
    ((hu.size i).mono (by linarith only)).deep hs, hflat i⟩⟩

/-- Gauge field flat given high initial order and flat defect. -/
theorem damp {z : ℂ} (hz : 1 ≤ ‖z‖) {f : Bool → VecF} (hf : Echo D s.L z f)
    (hc : ∀ i, Polite D (f i)) (hb : ∀ i, Under D (f i) 0)
    (hd : ∀ i, Deep D (Source.m s.v - 5) (f i))
    (hw : ∀ i b, Deep D b (PBH.gauge s (f i))) :
    ∀ i b, Deep D b (f i) := /-impl-/ by
  obtain ⟨cross, R, form⟩ := deck.gauge_form
  obtain ⟨hs, hL, ha, _, hi⟩ := tip_orders deck
  let S : Indix.Setup D (X 4) :=
    ⟨hs, s.L, c.α / 10, z, hL, ha, hz, PBH.gauge s, cross, R, 0, form⟩
  have h : S.Seed f := ⟨hc, hf, hb⟩
  exact Indix.Setup.damp (show S.High (Source.m s.v - 5) from hi) (h.global hd) hw

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Deck
