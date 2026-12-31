module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Chamber.SysWardDealer

/-!
# Accurate rescue at a junction

See ADS jbelt (rescue) and dstations (precision raising). This is
the high stage, after obtaining the first accuracy with placement.

* Start with through accuracy on the larger trail.
* End with high through accuracy, in the two-slot-testing sense,
  on the smaller trail.
* Control the changes in eligibility, price and support.

No actual placement assumptions are needed here on the metric fed
into rescue. The iteration uses the ability to buy aperture edits
(`Dealer`). All inaccuracies and tests here concern the **surrogate**,
after subtracting the retained part. Later the resulting accuracy will
support both full recovery and peeling off the original exterior.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

public section

open ZoomCalc D

namespace Chamber

variable [Request] [Design] [Forecast] [Zoom]

/-- Output at high precision. -/
structure Rescue (c : Chamber) (s : Stage) {b : Book} (v : Speed b) (A : c.Allow)
    (w₀ w : Wind c.full) : Prop where
  live : c.Live s A w
  price : Price (39 * c.p) (w.g 0 - w₀.g 0)
  fort : c.Fort s v (s.m.v 241.33) (0.341 * s.w) s.lastBand w
  same (X) : c.ann.level X < -2 * s.front ∨ ¬ Price (s.fy (0.34 * s.w)) (c.ann.level X) →
    w.g 0 X = w₀.g 0 X ∧ ∀ i, w.f 0 i X = w₀.f 0 i X
  tapped : c.Tapped s (20 * c.top) (c.carry s (c.arrears w))

end Chamber

/-- Precision raising at a junction. -/
class RescueTheory [Request] [Design] [Forecast] : Prop where
  game [Zoom] {c : Chamber} {s : Stage} {G r j}
      {b : Book} {v : Speed b} {A : c.Allow} {w₀} :
    c.Ticket s G r j → c.LoaderTicket s → b.Valid s → v.Valid s s.lastBand →
    c.Dealer s v A → c.Live s A c.lead → c.Live s A w₀ →
    Raw.PriceOn (c.Trail s (0.74 * s.front)) (40.4 * c.p) (c.arrears w₀) →
    c.Fort s v (s.m.v 241.26) (0.343 * s.w) s.lastBand w₀ →
    ∃ w, c.Rescue s v A w₀ w

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
