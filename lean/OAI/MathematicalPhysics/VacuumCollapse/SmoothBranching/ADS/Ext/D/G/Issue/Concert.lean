module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue.Credible
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.HeadLaw

/-!
# Retrieving the transition phases

Under the usual prerequisites on an annulus and year,
`i.roll` gives all the pitch data for the packet.
See the pitch certificate in `Head.Law`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Geo Head T.Glide

variable [Request] [Design] [Forecast] [Zoom]

/-- Inputs to the pitch recipe. -/
abbrev concert (i : Issue) : Concert i.menu :=
  ⟨i.ann, i.h₀.ann, i.y₀, i.y.x, i.cost, i.h₀.mz⟩

abbrev roll [Flute] (i : Issue) := i.concert.roll

namespace Credible
variable {i : Issue} (h : i.Credible)

include h

theorem ready : i.concert.Ready where
  pos := i.y.pos
  page := h.page
  X := h.x
  link := h.link
  regular := h.regular
  cost := by
    change 0 < i.cost
    eprice [i.y.pos]
  buffer := by
    change 1e12 * i.cost ≤ i.y.f * Dial.buffer i.menu
    eprice [i.y.pos]

variable [Camera] [Pen.Press] [Flute] [Heads]

theorem receipt : i.concert.Receipt := Heads.receipt h.ready

/-- Periodicity when using the axial lattice order of the arena. -/
theorem period (a y l W t z)
    (key : i.roll.Key a y)
    (ht : Turn (t * i.ann.pocketUnit * i.ann.red))
    (hz : Turn (z * i.ann.pocketUnit / 3 * i.h.mz)) :
    i.roll.Seam a (y, l + (i.roll.spindle a).delta y t z, W) (y,l,W) :=
  h.receipt.period i.h.mz h.mz h.mz_int h.mz_one
    (h.mz_price.mono (by
      change -(Roll.clarity i.menu i.y.f) / 10 ≤ - i.cost
      eprice [i.y.pos]))
    a y l W t z key ht hz

end Credible

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue
