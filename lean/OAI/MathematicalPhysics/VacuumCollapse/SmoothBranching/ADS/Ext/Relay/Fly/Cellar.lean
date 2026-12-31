module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Shelf
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastFilm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial

/-!
# Glider connectors in the relay

An interface for assembling the A layer:

* Basics of the piece (deck and sleeve builder).
* Viewing coordinates for admissible stage parameters.
* Shelf geometry of its halves and sleeves.

As in `Glide.Cinema`, the viewing coordinate method treats even the
slightly perturbed geometries very simply. It extends to situations
with several nominations (ADS especially rattach); here we'll need
to observe *exactly the same view* through a tip, given agreement
of the nominations only along a segment.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc DSL Geod T.Glide Stage Silo Rotate

variable [Request] [Design] [Forecast]

/-- Piece for the glider layer. -/
class Show [Request] [Design] [Forecast] [Block] where
  piece : Piecework
  colors : piece.colors = Fly.colors
  slots : piece.slots = Finset.range 4
  slot : piece.slot = Fly.slot
  drum [Zoom] : Ticket → Crop → Year.Color → Drum

/-- Using this piece. -/
class Fit [Block] [PiecerAll] [Show] : Prop where
  eq : Piecer.piece .fly = Show.piece

/-- Estimate threshold to be aggregated by `Margin`. -/
class Ceiling [Request] [Design] [Forecast] [Block] where
  val : ℝ
  pos : 0 < val
  tiny : val ≤ 1e-200

class Small [Block] [Ceiling] [Margin] : Prop where
  bound : Margin.ceiling ≤ Ceiling.val

/-! ## Extensions of the viewing geometry -/

variable [Block] [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema]

class Funded [Ceiling] : Prop where
  flight : Ceiling.val ≤ FlightTheory.threshold
  camera : Ceiling.val ≤ Cinema.threshold

section
variable [Zoom]

def View.path (h : Hall K) (v : View) : Set K :=
  Set.uIcc (h.ann.a * v.leg.hinge) v.Y

/-- Agreement along the observed segment up to v. -/
def Along (h : Hall K) (g g' : Background K) (v : View) : Prop :=
  ∀ y ∈ v.path h, g =ᶠ[nhdsZ (observed h g (v.bend h.ann y))] g'

/-- How observations change between metrics. -/
structure Replay (h : Hall K) (g g' : Background K) : Prop where
  match_path {v} : v.Good h → Along h g g' v → observed h g v = observed h g' v
  move (flip : Bool) (i : Iso) : (if flip then i = .rev else ∃ t z, i = .az t z) →
    NomMatch i Set.univ g g' →
    ∀ {v}, v.Good h →
      ∃ u : View, u.Good h ∧
        u.leg = (if flip then v.leg.rev else v.leg) ∧
        u.x = v.x ∧ u.margin h.ann = v.margin h.ann ∧
        u.cart h.ann = i.pos (v.cart h.ann) ∧
        observed h g' u = i.pos (observed h g v)

/-- Persistent geometry results (before a year is selected). -/
structure Palace (h : Hall K) (dw : ℝ) : Prop where
  flight : Station h dw FlightTheory.threshold
  camera : Station h dw Cinema.threshold
  replay {g g' w w'} : Reel h dw w g → Reel h dw w' g' → Replay h g g'

end

/-! ## Year results -/

variable [Aperture] [Vista] [Bell] [PiecerAll] [Rider] [Show]

section
variable [Zoom]

def lamp (f : Half K) : Lantern :=
  ⟨f.win.pos, f.light, f.canvas, f.shine, f.hinge, f.plus, f.minus, f.flag, f.haze⟩

abbrev drum (a : Take) : Drum :=
  Show.drum a.b.toTicket a.crop a.color

def frame (a : Take) (e : Bool) : Coord K → View :=
  (drum a).frame a.b.hall a.color e

/-- Agreement through exposed tips, even when the nomination
agreement is only along the segment. For different crops we
require the launch to meet depth thresholds. -/
def Rerun (a b : Take) : Prop :=
  ∀ v w, ∀ {e c}, (a.half e v).Shows c →
    let h := a.b.hall
    let bound := limit h a.b.slip.dial
    let y := frame a e c
    (a.crop = b.crop ∨ 2 * max (bound a.crop) (bound b.crop) ≤ y.x) →
    Along h (a.b.nom v) (b.b.nom w) y →
    (a.half e v).Tip (b.half e w) c ∧
      let x := (a.half e v).win.pos c
      a.band v x = b.band w x

/-- Lamp location and illumination. -/
structure Seen (a : Take) : Prop where
  lights (e v) : Lights a.b.hall a.b.slip.dial (a.b.nom v)
    a.color e a.crop (lamp (a.half e v)) (drum a)
  germ {e v c} : (lamp (a.half e v)).Shows c →
    observed a.b.hall (a.b.nom v) ∘ frame a e =ᶠ[nhdsZ c] (a.half e v).win.pos

def sleeve (b : Brochure) (v : K) : ℕ → Sleeve K :=
  (Piecer.piece Role.fly).sleeveK b.print (b.ledger v)

/-- Slotting. -/
structure Seating (b : Brochure) : Prop where
  formula (v k) :
    let score := pointsAt b.hall b.slip.dial (b.nom v) (Leg.get k)
    sleeve b v k = ⟨fun _ => score, score, fun _ => .blank⟩
  lifts (k) : Lifts (fun z : K × K4 => pointsAt b.hall b.slip.dial (b.nom z.1) k z.2)
  link {v} {r : Hy (Ledger ℝ)} : (b.ledger v).Link r →
    ∀ k : ℕ, (sleeve b v k).Link ((Piecer.piece Role.fly).sleeveRaw b.print r k)

variable [AlmanacTables] [Desk] [Calendar]

/-- Camera guarantees for any snapshot in the year. -/
structure Filmstock (s : Stagebill) : Prop where
  reel (v) {w} : 100 * fare Calendar.dw ≤ w → s.w ≤ w →
    Reel s.b.hall Calendar.dw w (s.b.nom v)
  fwd : Lifts (fun z : K × K4 => (viewer s.b.hall (s.b.nom z.1)).map z.2)
  lifts : Lifts (fun z : K × K4 => reverseMap s.b.hall (s.b.nom z.1) z.2)

structure Screenings (p : Province) : Prop where
  palace : Palace p.hall Calendar.dw
  film {s} : Stagebill.OK s p → Filmstock s
  seating {s} : Stagebill.OK s p → Seating s.b
  timing {s} : Stagebill.OK s p → ∀ k,
    Timing s.b.hall s.b.slip.dial k (Show.drum s.b.toTicket k)
  seen {a} : Take.Valid a p → a.role = .fly → Seen a
  rerun {a b} : Take.Valid a p → Take.Valid b p → a.role = .fly → a.Same b → Rerun a b

end

/-- The spatial interface for the glider layer in the relay. We'll
also use `Fit` (to identify colors, slots) and the general relay
facts (`Film` etc). -/
class Cellar : Prop where
  screens [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} :
    p.OK → Screenings p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly
