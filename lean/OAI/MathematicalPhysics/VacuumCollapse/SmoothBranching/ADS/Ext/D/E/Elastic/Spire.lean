module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Wage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Taylor.API

/-!
# Compact transmission

F.D5 and ADS annuli. Interaction expansion, placement tests and
compact solver with compatible precision.

* See `Taylor.API` for Ticket conditions (including locality
  of the primary launch correction).
* See `Wage` for the Wages (solve at controlled loss for
  sufficiently accurate perturbations of these stencils),
  `Ingot` for placement diagnostics, `Touch` for the Battery.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open ZoomCalc Ultra

open Wage Taylor Place Place.Voltage

class Spire [Request] [Design] [Symbol.Boards] [FrameTheory] [Ingot] [Touch.Battery] where
  H : ℕ
  pos : 0 < H
  bound : H ≤ c 16
  ticket : Ticket
  fee : ticket.fee ≤ c 16
  suitable : ∃ C ≤ c 16, Suitable Rung.freq ticket C
  square : Tailor .square
  loom : Tailor .loom
  square_tickets : ∃ C ≤ c 16, Tickets Rung.freq H ticket square C
  loom_tickets : ∃ C ≤ c 16, Tickets Rung.freq H ticket loom C
  square_wages : Wages Storm.square H square
  loom_wages : Wages Storm.loom H loom

  pay_supp [Forecast] [Zoom] {k} {proj : Storm 2 → Tempest k 2}
      {P P' : Type} [Reps P P'] {b : Book} {s : Stall b k P} {l}
      (t : Tailor k) (hs : s.Ready proj l) {w g h q} :
    l.SpanOK w → l.OpenOK g → l.BulkOK h →
    Price q w → Price q g → Price q h →
    ∀ μ ν p x, t.pay s.stamp w g h μ ν p x ≠ 0 → l.X.fits p x
  mend_supp [Forecast] [Zoom] {k} {proj : Storm 2 → Tempest k 2}
      {P P' : Type} [Reps P P'] {b : Book} {s : Stall b k P} {l}
      (t : Tailor k) (hs : s.Ready proj l) {w g q} :
    l.SpanOK w → l.OpenOK g → Price q w → Price q g →
    ∀ i a b p z, t.mend s.stamp w g i a b p z ≠ 0 → (l.M i).fits p z

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic
