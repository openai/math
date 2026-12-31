module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetLow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEvent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Passport.Facing

/-!
# Comparing zones

At times we work with more than one run of a zone construction.
Think e.g. an auxiliary upper region and the genuine upper region.
The nominations (base metrics to design the rays) may differ, so one
comeback is to compare within the zone, given local agreement
of nominations there.

Here is the currency for that comparison. Assume a common zone
on the two sides for the **first** year; one level will do.
Assume both the first and next nominations agree on that zone.
Ask for

* facing (symmetry inputs) on that zone, even between crops;
* zone score agreement for the **next** year (in a range).

Thus in particular we can sustain a common zone, as long as we can
get the nomination agreements. Think of each zone as having a wide
apron for movement and change of year, allowing us to recover the
rays from fairly local data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Silo

namespace Wallet

variable [Request] [Design] [Forecast] [Zoom] [Loom] [Press]

/-- Panel score at a snapshot. -/
def gauge (b : Brochure) (v : K) (P : Panel) : KV 4 → K :=
  P.read (Loom.atlasK b.print (b.ledger v))

/-- One level set. -/
def mask (b : Brochure) (v : K) (P : Panel) (a : ℝ) : Set (KV 4) :=
  {x | Room.Zones.capped (gauge b v P x) a}

/-- The range we check. -/
def prune (s : K) : K := max (-12) (min 12 s)

/-- Facing on one region. -/
def reflectHere (b f : Brochure) (v w : K) (U : Set (KV 4)) : Prop :=
  ∀ c c', ∀ cell, cell ∈ Press.cells c → cell ∈ Press.cells c' →
    Passport.Facing (b.slip.year.pen cell 20000) (b.slip.leaflet.ratio cell)
      U .ident false false
      (Press.staveK b.print (b.ledger v) c cell)
      (Press.staveK f.print (f.ledger w) c' cell)
      (Press.bandK b.print (b.ledger v) c cell)
      (Press.bandK f.print (f.ledger w) c' cell)

variable (c f : Coupon) (v w : K) (P : Panel) (a : ℝ)

/-- Premise of the comparison. -/
structure Silvering : Prop where
  panel : P ≠ .wide
  level : a ∈ Set.Icc (-9) 9
  match_ : mask c.y v P a = mask f.y w P a
  pair : c.pair = f.pair
  ticket (d : Bool) : (c.day d).toTicket = (f.day d).toTicket
  nom (d : Bool) : Set.EqOn ((c.day d).nom v) ((f.day d).nom w) (mask c.y v P a)
  graze (d : Bool) : P = .upper →
    ((c.day d).ledger v).graze = ((f.day d).ledger w).graze

/-- Conclusion of the comparison. -/
structure Mirrored : Prop where
  face (d : Bool) : reflectHere (c.day d) (f.day d) v w (mask c.y v P a)
  score (x) : c.pair → prune (gauge c.z v P x) = prune (gauge f.z w P x)

omit [Press] in
/-- Both directions. -/
theorem Silvering.symm {c f : Coupon} {v w : K} {P : Panel} {a : ℝ}
    (h : Silvering c f v w P a) :
    Silvering f c w v P a :=
  ⟨h.panel, h.level, h.match_.symm, h.pair.symm, fun d => (h.ticket d).symm,
    fun d => h.match_ ▸ (h.nom d).symm, fun d hp => (h.graze d hp).symm⟩

end Wallet

open Stage Wallet

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider]
variable [Loom] [Press]

/-- For all admissible ensembles. -/
class Silver : Prop where
  mirrors [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {e f : Ensemble}
    {v w P a} :
    p.OK → e.OK p → f.OK p →
    Silvering e.coupon f.coupon v w P a → Mirrored e.coupon f.coupon v w P a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay
