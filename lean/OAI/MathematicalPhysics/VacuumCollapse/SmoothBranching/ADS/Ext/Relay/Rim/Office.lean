module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Cast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Window
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTake

/-!
# Working across years on common ground

Use a fixed province (in particular, the same static park geometry).
`Ground` holds the province. Use the ingredients of `Rim.recipe`
there, in particular the congruences with paint (`Ground.piece`).
When the event conditions hold we have exactly the pieces and
takes furnished by the recipe.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Silo

variable [Zoom]

structure Ground extends Province where
  small : 0 < hall.d ∧ hall.d ≤ 0.5

namespace Ground
variable (p : Ground)

def park : Park := ⟨p.hall.d, p.small, p.hall.ann⟩

variable [Request] [Design] [Block]

/-- Immutable baseline. -/
def idle (i : Seat) : Ride p.park i :=
  ⟨0, p.hall.ann.gCart⟩

def height (i : Seat) :=
  match i.band with
  | .mid => 1
  | _ =>
    (p.idle {i with south := false}).level
      (p.park.m.corner pen i.gate (decide (i.band = Band.right))).u

variable [Forecast]

/-- A typical congruence. -/
def ride (b : Brochure) (i : Seat) (v : K) : Ride p.park i :=
  ⟨b.slip.dial.Δ ^ 2, b.nom v⟩

def annual (b : Brochure) : Annual :=
  Annual.read (.fromHall p.hall b.slip.leaflet b.slip.dial) (issue b.print)

def pane (b : Brochure) (i : Seat) (v : K) : Pane K :=
  (p.annual b).u.pane paint i (b.nom v)

def piece (b : Brochure) (i : Seat) (c : Crop) (v : K) : Piece K :=
  (p.annual b).piece i c (b.nom v)

def half (b : Brochure) (i : Seat) (c : Crop) (v : K) : Half K :=
  (p.annual b).half i c (b.nom v)

end Ground

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell]
variable [AlmanacTables] [Desk] [Calendar]

/-- Working price for shooting at incoming width w. -/
def fare (w : ℝ) := 10 * (Calendar.dw * s 650 + w)

def ground [Rider] {p : Province} (hp : p.OK) : Ground :=
  ⟨p, by
    have hd := hp.conditions.coins.d
    have he := hp.conditions.margin Calendar.today
    exact ⟨hd.pos, hp.conditions.d_le_eta.trans <| he.eta_tiny.trans (by norm_num)⟩⟩

open Desk in
theorem reads_dial {p : Province} {j b w} (h : Event p j b w) :
    Reads b.slip.dial b.print.year.dial := by
  apply b.slip.reads_dial h.edition.date.age h.edition.date.oldPage
  · rw [h.edition.slip]
    filter_upwards [h.edition.year, X_shift j] with k r u
    rw [r]; exact u
  rw [h.edition.slip]
  filter_upwards [h.edition.year, X_shift (j-1)] with k r u
  rw [sub_eq_add_neg, Mark.shift_add] at u
  rw [r]; exact u

variable {p : Ground}

theorem annual_ground {j b w} (h : Event p.toProvince j b w) :
    annual b.print = p.annual b :=
  annual_eq h.card (reads_dial h)

variable [Show] [Cast] [PiecerAll] [Fit]

structure Slot (a : Take) (i : Seat) : Prop where
  role : a.role = .rim
  color : a.color = i.color

variable {a : Take}

omit [Aperture] [Vista] [Bell] [AlmanacTables] [Desk] [Calendar] in
theorem Slot.of_plays (r : a.role = .rim) (ha : a.plays) (e : Bool) :
    Slot a (Seat.ofColor a.color e) := by
  rw [Take.plays, r, cast_piece] at ha
  exact ⟨r, (Seat.color_ofColor ha e).symm⟩

namespace Slot
variable {i : Seat} (s : Slot a i)
include s

omit [Aperture] [Vista] [Bell] [AlmanacTables] [Desk] [Calendar] in
theorem plays : a.plays := by
  rw [Take.plays, s.role, s.color, cast_piece]
  exact i.color_mem

variable {j w} (h : Event p.toProvince j a.b w)
include h

theorem half : a.half i.south = p.half a.b i a.crop := by
  funext v
  rw [Take.half, s.role, cast_piece, s.color]
  dsimp only [recipe, Annual.deck]
  rw [annual_ground h, Seat.ofColor_color]
  rfl

theorem band (v x) : a.band v x = p.park.ε 630 := by
  rw [Take.band, s.role, cast_piece]
  dsimp only [recipe, Annual.deck]
  rw [annual_ground h]
  rfl

end Slot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim
