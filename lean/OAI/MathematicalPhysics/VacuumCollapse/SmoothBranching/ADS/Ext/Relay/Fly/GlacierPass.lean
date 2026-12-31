module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Shelf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastFilm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf.Pier

/-!
# Glider connector geometry for activation

The active position is a small deformation of the stationary
one; this applies in each snapshot and there are comparison
estimates between snapshots. In mooring range we can pay with
the connector footprint, or with a mouth region acquired earlier;
close enough to a mouth we're sure to have the latter kind
of payment. Here are statements for use in the optics.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide Stage Silo

open Geod
open ZoomCalc.Cart (size)

section
variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema]

/-- Dependence on the extra variable. Also perturbations of
observed points, as seen in the viewing coordinates. -/
structure Floe [Zoom] (h : Hall K) (g : K → Background K) : Prop where
  neigh (v v') : Neighbor h (g v) (g v') (h.d ^ s 649 * min 1 |v'-v|)
  rev_lip (v x y) : size (reverseMap h (g v) x - reverseMap h (g v) y) ≤ 1.01 * size (x-y)
  rev_sway (v v' x) :
    size (reverseMap h (g v) x - reverseMap h (g v') x) ≤ h.d ^ s 648 * min 1 |v'-v|
  lift (v v' : K) (u : View) (y) :
    |u.x| ≤ 2 * tip h → size (y - observed h (g v) u) ≤ h.d ^ s 604 →
      ∃ w : View, w.leg = u.leg ∧ observed h (g v') w = y ∧
        size (w.q - u.q) ≤ size (y - observed h (g v) u) / h.d ^ s 602 +
          h.d ^ s 647 * min 1 |v'-v|

variable [Aperture] [Vista] [Bell] [Rider]

class Slide : Prop where
  floe [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s : Stagebill} :
    p.OK → s.OK p → Floe s.b.hall s.b.nom
  across [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {e : Ensemble} :
    p.OK → e.OK p →
    let y := e.y.b
    let z := e.z.b
    ∀ v x, size (reverseMap y.hall (y.nom v) x - reverseMap z.hall (z.nom v) x) ≤
      mon (y.slip.x * y.slip.page.v 219)

variable [Loom]

/-- Mooring payoffs. -/
structure Sighted [Zoom] (b : Brochure) : Prop where
  moor (v : K) {u} : Moor b.hall b.slip.dial u →
    let x := observed b.hall (b.nom v) u
    0.99 * b.slip.dial.a ≤ b.hall.level x ∧ b.hall.floor x ≤ 0 ∧ Hall.radius x < 4 ∧
      ∀ {j}, 4 ≤ j → Gulf.Salvage b j (-7) v x
  pay (v : K) {u} : Pay b.hall b.slip.dial u →
    Gulf.Salvage b 3 10 v (observed b.hall (b.nom v) u)

class Nest : Prop where
  sighted [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s : Stagebill} :
    p.OK → s.OK p → Sighted s.b

end

/-- Clearance even for a zone used to compare at crossings
(the shorter version). -/
class Smock [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell]
    [Rider] [PiecerAll] : Prop where
  dark [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {a : Take} :
    p.OK → a.Valid p → a.role = .fly → ∀ e v {c}, 0 < (a.half e v).haze true c →
      let x := (a.half e v).win.pos c
      a.b.hall.level x ≤ 0.2 * a.b.slip.dial.Hdiam → ¬ a.b.slip.dial.Admit a.b.hall.ann 445 x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly
