module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Credit.Cast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ribbon.Loom

/-!
# Optical transaction interface

One wing of a pen. Two calls:

* Warm. Heat and aim transaction: this pair is to deliver a given
  increment of the optical equation (at the queried directions) at
  cost `d`. This is the quadratic aiming of ADS.
* Cool. For fresh physical transactions and soft-metric change,
  cancel their optical contribution with one more transaction.
  Linear order.

All conclusions on responses (`Venue.item`) refer to the isolated
leading calculation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Visage

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Credit Pass Ribbon

section

variable [Request] [Design] [Forecast]

/-- Requested price for the soft term. -/
def softPrice (y : Year) (d : ℝ) : ℝ := d - y.x * c 164

/-- Requested wage for a fresh physical transaction or isolated pair. -/
def opponentWage (y : Year) (j : Year.Rank) (d : ℝ) (solo : Bool) : ℝ :=
  if solo then d - 2 * y.fare j false true - y.x * c 164
  else d - 24 * y.p j - y.x * c 164

variable [Zoom] (e : Venue) (i : Fin e.y.steps)

def warm (air : K → Set K4) : Lease :=
  ⟨e.y.uRich, radial e.y e.j i.val + e.y.step / 2, i.val + 1, air⟩

def cool : Lease :=
  ⟨e.y.uRich, radial e.y e.j (i.val + 1), i.val + 1, fun _ => ∅⟩

def intake : Lease :=
  ⟨e.y.x / e.y.menu.v 244.65, radial e.y e.j i.val + 0.75 * e.y.step, i.val + 1, fun _ => ∅⟩

variable {e} (w : e.Wings)

abbrev addr (t : Task) : Addr e.y := ⟨i, w.2, t⟩

/-- A response at this step and wing. -/
abbrev payout [Pen.Press] [Pen.Chief] (t : Task) : Item e.y → Head :=
  e.item w.1 (addr i w t)

abbrev Admitted (l : Lease) (t : Task) : ℝ → Item e.y → Prop :=
  Item.Eligible e.desk l (e.gear w.1).tiled w.1 (addr i w t)

/-- Opponent in a cooling transaction. -/
structure Opponent {e : Venue} (i : Fin e.y.steps) (d : ℝ) (w : e.Wings)
    (s : Spool) (t : Task) (f : Item e.y) : Prop where
  admitted : Admitted i w (intake e i) t (opponentWage e.y e.j d t.solo) f
  mirror : f.Mirror e.group
  housed : Housed w s 0.17 0.116 f

/-- Soft input in a cooling transaction. -/
structure Wash {e : Venue} (i : Fin e.y.steps) (d : ℝ) (w : e.Wings)
    (s : Spool) (m : Dye) : Prop where
  price (v t x) : Price (softPrice e.y d) (m v t x)
  periodic (v) {t t'} : IntK (t - t') → m v t = m v t'
  untiled : (e.gear w.1).tiled = false → ∀ v t t', m v t = m v t'
  jumps (t) : Film.Turns e.group (fun v => m v t)
  lifts : Lifts (fun p : K × K × K4 => m p.1 p.2.1 p.2.2)
  woven : ∃ f : Pos → Rotate.RM, Woven (e.wing w) (intake e i).S (intake e i).u f ∧
    ∀ p, Lit w s 0.03 0.6 p →
      f p = m p.1 (clk w p) (actual (e.wing w) p)
  support (v t x) : m v t x ≠ 0 → Touch w s 0.17 0.116 v x t

variable [Pen.Press] [Pen.Chief]

/-- Result of a warming transaction. -/
structure Warm {e : Venue} (r : Tray) (i : Fin e.y.steps) (d : ℝ) (w : e.Wings)
    (air : K → Set K4) (D : Tone.Demand Unit) (f : WingKit e.y true) : Prop where
  issued : e.Issued (warm e i air) i d true w f
  screened (v) : e.Screened w v {x | (v, x) ∉ r.safe} f
  optical (v x P) : ((v, x), P) ∈ r.query →
    Price (d + 2 * e.y.x)
      ((e.wingHead i true w f).2 v (x, ray e v x P) - D.goal ((spectator v, x), P))

/-- Result of a cooling transaction. -/
structure Cool {e : Venue} (r : Tray) (i : Fin e.y.steps) (d : ℝ) (w : e.Wings)
    (vac iso : Item e.y) (m : Dye) (f : Item e.y) : Prop where
  admitted : Admitted i w (cool e i) .cool (wage e.y e.j d .cool) f
  mirror : f.Mirror e.group
  dark (v q neg) : e.Dark w v {x | (v, x) ∉ r.safe} (f q neg)
  physical (v x) : Price (d + 2 * e.y.x) ((payout i w .cool f).1 v x)
  optical (v x P) : ((v, x), P) ∈ r.query →
    Price (d + 2 * e.y.x)
      ((payout i w .cool f + payout i w .vac vac + payout i w .iso iso +
        e.linear m.mean).2 v (x, ray e v x P))

end

/-- Optical transactions for activation. -/
class Theory [Request] [Design] [Forecast] [Pen.Press] [Pen.Chief] : Prop where
  warm : ∀ [Zoom] {r : Tray} {e : Venue} {i d w} {s : Spool} {air D win},
    e.OK → r.OK e → s.Works r e w → 52 * e.y.p e.j ≤ d →
    (Visage.warm e i air).Good e.y e.j → (∀ v x, (v, x) ∈ r.safe → x ∈ air v) →
    Optical r e i d w s D win →
    ∃ f, Warm r i d w air D f
  cool : ∀ [Zoom] {r : Tray} {e : Venue} {i d w} {s : Spool} {vac iso m},
    e.OK → r.OK e → s.Works r e w → 52 * e.y.p e.j ≤ d →
    Opponent i d w s .vac vac → Opponent i d w s .iso iso →
    Wash i d w s m →
    ∃ f, Cool r i d w vac iso m f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Visage
