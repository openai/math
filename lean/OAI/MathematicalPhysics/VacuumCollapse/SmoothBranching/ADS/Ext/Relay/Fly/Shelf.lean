module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Cinema

/-!
# Glider connectors: shelves

The layer has one slot per leg, two colors per reversal pair of legs.
In stationary coordinates we can describe the positions, phases of
painting (e.g. which of two colors lights up), and the through-scores
attached to the slots.

This file has common vocabulary and geometry contracts used for the
spatial arguments. These don't involve any calibration of shifts,
chirps, etc. Some convenient realized-geometry vocabulary is separately
in `Glide.Face`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc DSL Geod T.Glide

def Leg.num : Leg → ℕ
  | .right => 0
  | .left => 1
  | .north => 2
  | .south => 3

def Leg.get : ℕ → Leg
  | 0 => .right
  | 1 => .left
  | 2 => .north
  | _ => .south

theorem Leg.get_num (k : Leg) : Leg.get k.num = k := by cases k <;> rfl
theorem Leg.lt (k : Leg) : k.num < 4 := by cases k <;> decide
theorem Leg.num_get {n} (h : n < 4) : (Leg.get n).num = n := by interval_cases n <;> rfl

def Leg.pair : Leg → Model
  | .right => .right
  | .left => .left
  | .north | .south => .long

def Leg.bit : Leg → Bool
  | .south => true
  | _ => false

theorem Leg.runs (k : Leg) : k.pair.leg k.bit = k := by cases k <;> rfl

theorem Leg.pair_leg (m : Model) (e : Bool) : (m.leg e).pair = m := by
  cases m <;> cases e <;> rfl

theorem Leg.rev_leg (m : Model) (e : Bool) : (m.leg e).rev = m.leg (!e) := by
  cases m <;> cases e <;> rfl

/-- Color number. -/
def id6 : Model → Bool → Fin 6
  | .right, false => 0
  | .right, true => 1
  | .left, false => 2
  | .left, true => 3
  | .long, false => 4
  | .long, true => 5

variable [Request] [Design]

def model (c : Year.Color) : Model :=
  if c.val < 2 then .right else if c.val < 4 then .left else .long

def shade (c : Year.Color) : Bool := c.val == 1 || c.val == 3 || c.val == 5

theorem colors_bound : 6 ≤ c 50 := by
  apply le_trans _ (Design.spaced.start (q := 50) (by decide))
  exact le_trans (by decide +kernel : 6 ≤ 2^4096) (Slot.base_step _).le

def colors : Finset Year.Color :=
  Finset.univ.map (Fin.castLEEmb colors_bound)

def color (m : Model) (i : Bool) : Year.Color := Fin.castLE colors_bound (id6 m i)

theorem model_color (m : Model) (i : Bool) : model (color m i) = m := by
  cases m <;> cases i <;> rfl

theorem shade_color (m : Model) (i : Bool) : shade (color m i) = i := by
  cases m <;> cases i <;> rfl

theorem color_mem (m : Model) (i : Bool) : color m i ∈ colors :=
  Finset.mem_map.mpr ⟨id6 m i, Finset.mem_univ _, rfl⟩

theorem encode {j : Year.Color} (hj : j ∈ colors) : color (model j) (shade j) = j := by
  obtain ⟨n,-,rfl⟩ := Finset.mem_map.mp hj
  fin_cases n <;> rfl

def slot (j : Year.Color) (e : Bool) := ((model j).leg e).num

/-! ## Positions

The map and its inverse. Score computed from view coordinates.
-/

variable [Block] [Zoom]

variable [Forecast] [T.Ridge] [Loop] [Cap] [FlightTheory] [Cinema]
variable (h : Hall K) (w : D.Dial K) (g : Background K)

def viewer : Viewer := ⟨(Cinema.camera.move h g).fwd⟩

def observed (v : View) : K4 := (viewer h g).pos h v

def reverseMap : K4 → K4 := (Cinema.camera.move h g).rev

/-- Score as seen in stationary coordinates. -/
def points (k : Leg) (p : K4) : K :=
  min (depth h w (h.level p)) (((Cinema.camera.sensor h).edge k p - gap h) / w.Δ)

/-- Slot contribution in actual coordinates (more room than
the focus-level score, for tracking exposures). -/
def pointsAt (k : Leg) (p : K4) : K :=
  min 30 (max (-70) (points h w k (reverseMap h g p)))

/-! ## Working regions

The mooring region will have a little more room in the angular
direction even than given by the scores.
-/

structure Moor (v : View) : Prop where
  good : v.Good h
  depth : -6 ≤ Fly.depth h w v.x
  angle : gap h - 115 * w.Δ ≤ v.margin h.ann

structure Pay (v : View) : Prop extends Moor h w v where
  angle_low : v.margin h.ann ≤ gap h - 95 * w.Δ

/-! ## Lamps

A single lamp with a shortened canvas and (possibly broader)
flag and halo. Paints depend only on label depth and time.
-/

structure Lantern where
  pos : Coord K → K4
  light : Coord K → K
  canvas : Coord K → K
  shine : Launch K → K
  hinge : Coord K → K
  plus : Coord K → K
  minus : Coord K → K
  flag : Coord K → K
  haze : Bool → Coord K → K

/-- Depth-dependent knobs of an individual lamp. `beat` for
tracking particularly bright bands through a shelf. -/
structure Drum where
  gain : K → K
  beat : K → K
  power : K → K

variable (j : Year.Color) (e : Bool)

def Drum.frame (d : Drum) (c : Coord K) : View :=
  Table.view h (model j) (Table.of h (model j)) e (scaleTime h d.gain c)

/-- Exposed even if behind the light. -/
def Lantern.Shows (l : Lantern) (c : Coord K) : Prop :=
  0 < l.light c ∨ 0 < l.flag c ∨ ∃ i, 0 < l.haze i c

/-- From a snapshot. In applications we'll additionally
have aperture criteria from the lens construction; in particular
between two lighted points light persists. -/
structure Lights (crop : Crop) (l : Lantern) (d : Drum) : Prop where
  gain (x) : d.gain x ∈ Set.Icc 0.9 1.1
  shine (b) : l.shine b = d.power (level h.ann b)
  power {x} : 0 < d.beat x → d.power x = 1
  peak {c} : 0 < l.shine c.1 → 0 ≤ (d.frame h j e c).clear h w → l.canvas c = 1
  short {c} : 0 < l.light c → -3 ≤ (d.frame h j e c).clear h w
  shows {c} : l.Shows c →
    Viewer.Envelope h w crop (d.frame h j e c) ∧
    observed h g (d.frame h j e c) = l.pos c
  near {c} : 0 < l.haze true c → -9 ≤ (d.frame h j e c).clear h w
  plus {c} : (0 < l.plus c ∨ l.hinge c < 1) → c.2 ≤ w.Δ
  minus {c} : (0 < l.minus c ∨ 0 < l.hinge c) → -w.Δ ≤ c.2

/-- Timing the different colors on a shelf. -/
structure Timing (crop : Crop) (d : Year.Color → Drum) : Prop where
  beat (m x) : -3 ≤ depth h w x → 2 * limit h w crop ≤ x →
    ∃ i, (d (color m i)).beat x = 1
  beat_lifts (k) : Lifts (d k).beat
  beat_lip (k x y) : w.a * w.Δ ^ 7 * |(d k).beat x - (d k).beat y| ≤ |x - y|

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly
