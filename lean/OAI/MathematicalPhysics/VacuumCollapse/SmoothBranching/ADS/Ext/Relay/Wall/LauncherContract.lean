module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.LauncherCinch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastTip
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Core
import Mathlib.Tactic.Ring

/-!
# Wall launchers

The wall layer uses two stave colors (two "copies"). Each consists of two
wings by hemisphere. For each hemisphere and copy we rely on a single
chart, including the important angular turns. In constructing and using
the wall, it helps to access these charts in addition to the actual
geometric-optics data. Think e.g. of steering a polar pencil to relay
with this construction along one of its edges.

Here are the builders, and the criteria from the point of view of
geometry. See ADS rgeo, `Course` and `Cinch`. They include quantitative
estimates throughout the angle band, through first variations; comparison
across nominations, years and under rotations/reversal; and a certain
local analyticity criterion (useful for sharp pose estimates).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Stage Silo

/-! ## Two colors and two slots -/

section

def Copy.slot : Copy → ℕ
  | .plus => 0
  | .minus => 1

def Copy.ofSlot (n : ℕ) : Copy :=
  if n = 0 then .plus else .minus

def Copy.slots : Finset ℕ := Finset.range 2

theorem Copy.ofSlot_slot (w : Copy) : ofSlot w.slot = w := by cases w <;> rfl

theorem Copy.slot_mem (w : Copy) : w.slot ∈ slots := by cases w <;> decide

theorem Copy.slot_ofSlot {n : ℕ} (hn : n ∈ slots) : (ofSlot n).slot = n := by
  rw [slots, Finset.mem_range] at hn
  match n with
  | 0 | 1 => rfl
  | _+2 => omega

variable [Request] [Design]

def Copy.color (w : Copy) : Year.Color :=
  ⟨w.slot, by
    have h : 1 < c 50 :=
      lt_of_le_of_lt Request.pos <| (Slot.lt_step _).trans_le (c_start (by decide))
    have k : w.slot < 2 := Finset.mem_range.mp w.slot_mem
    omega⟩

def Copy.ofColor (i : Year.Color) := ofSlot i.val

def Copy.colors : Finset Year.Color := {plus.color, minus.color}

theorem Copy.ofColor_color (w : Copy) : ofColor w.color = w := w.ofSlot_slot

theorem Copy.color_mem (w : Copy) : w.color ∈ colors := by cases w <;> simp [colors]

theorem Copy.color_ofColor {i : Year.Color} (h : i ∈ colors) : (ofColor i).color = i := by
  simp only [colors, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl <;> rw [ofColor_color]

end

/-! ## Builders -/

section
variable [Request] [Design] [Forecast]

/-- Pencils and their associated trajectory charts. -/
structure Studio where
  chartRaw : Print → Ledger ℝ → Copy → Bool → Course ℝ
  halfRaw : Print → Ledger ℝ → Copy → Bool → Half ℝ
  chartK [Zoom] : Hy Print → Ledger K → Copy → Bool → Course K
  halfK [Zoom] : Hy Print → Ledger K → Copy → Bool → Half K
  /-- Pitch parameter and tile factor (reported for checking formulas). -/
  pitch : ℝ
  factor [Zoom] : Hy Print → Copy → K

/-- Bundle in the sleeves to make a piece. -/
structure Addon where
  raw : Print → Ledger ℝ → Copy → Sleeve ℝ
  zoom [Zoom] : Hy Print → Ledger K → Copy → Sleeve K

variable [Block]

def Studio.piece (f : Studio) (add : Addon) : Piecework where
  colors := Copy.colors
  slots := Copy.slots
  slot i _ := (Copy.ofColor i).slot
  deckRaw p l i := {
    half := fun _ => f.halfRaw p l (.ofColor i)
    band := fun _ _ => p.hall.d ^ s 630
  }
  deckK p l i := {
    half := fun _ => f.halfK p l (.ofColor i)
    band := fun _ _ => (shadowCard p).hall.d ^ s 630
  }
  sleeveRaw p l n := add.raw p l (.ofSlot n)
  sleeveK p l n := add.zoom p l (.ofSlot n)

/-- Claiming the wall launch in an assembly, when the indicated
studio was used in building the piece. -/
def Studio.cast [PiecerAll] (f : Studio) : Prop :=
  ∃ add, Piecer.piece .wall = f.piece add

/-- Supply studios. Requirements stated separately;
to use a studio, meet the two smallness thresholds. -/
class Factory where
  rig : Grain → Studio
  permit : Grain → Margin → Prop
  prep : PreGrains (fun g => Prepares (permit g))

abbrev Factory.studio [Factory] [g : Grain] : Studio := rig g

abbrev Factory.booked [Factory] [g : Grain] [m : Margin] : Prop := permit g m

end

/-! ## Accessors and rigging -/

namespace Studio
variable [Request] [Design] [Forecast] [Zoom] (f : Studio)

def chart (b : Brochure) (w : Copy) (e : Bool) (v : K) : Course K :=
  f.chartK b.print (b.ledger v) w e

def half (b : Brochure) (w : Copy) (e : Bool) (v : K) : Half K :=
  f.halfK b.print (b.ledger v) w e

variable [Block] [Grain]

def rig (b : Brochure) (w : Copy) (e : Bool) : Rig K where
  p := K.real Grain.p
  s := b.hall.s
  copy := w
  south := e
  w := b.slip.width.wide
  ν := b.hall.d ^ s 269.9
  ℓ := K.real f.pitch
  k := f.factor b.print w

/-- Put the place accessor in ambient physical coordinates. -/
def place (b : Brochure) (w : Copy) (e : Bool) (v : K) : Param K → Pt K :=
  (f.chart b w e v).place b.hall.s e

end Studio

namespace Studio

variable [Request] [Design] [Forecast] [Block] [PiecerAll]
variable {f : Studio} (hf : f.cast)
include hf

theorem cast.colors : (Piecer.piece .wall).colors = Copy.colors := by
  obtain ⟨_,h⟩ := hf
  rw [h]
  rfl

theorem cast.slots : (Piecer.piece .wall).slots = Copy.slots := by
  obtain ⟨_,h⟩ := hf
  rw [h]
  rfl

theorem cast.slot (i e) : (Piecer.piece .wall).slot i e = (Copy.ofColor i).slot := by
  obtain ⟨_,h⟩ := hf
  rw [h]
  rfl

variable [Zoom] {a : Take} (ha : a.role = .wall)
include ha

theorem cast.plays : a.plays ↔ a.color ∈ Copy.colors := by
  rw [Take.plays, ha, hf.colors]

theorem cast.half : a.half = f.half a.b (.ofColor a.color) := by
  obtain ⟨_,h⟩ := hf
  funext e v
  rw [Take.half, ha, h]
  rfl

theorem cast.band : a.band = (fun _ _ => (shadowCard a.b.print).hall.d ^ s 630) := by
  obtain ⟨_,h⟩ := hf
  funext v x
  rw [Take.band, ha, h]
  rfl

end Studio

/-! ## Motion vocabulary -/

section
variable [Zoom]

/-- Time shift on parameters, in unflipped coordinates. -/
def later (t : K) (z : Param K) : Param K := z + t • axis 2

/-- Chart viewed after time shift (for comparing a second chart to the first). -/
def Course.later (c : Course K) (t : K) : Course K :=
  fun z => c (Wall.later t z) - (t,0,0)

/-- Parameter shift corresponding to unflipped time and yaw. -/
def slide (t a : K) (z : Param K) : Param K :=
  z + (a • axis 0 + t • axis 2)

def yaw (a : K) (n : Vec K) : Vec K :=
  ![a.cos * n 0 - a.sin * n 1, a.sin * n 0 + a.cos * n 1, n 2]

/-- Physical state shift corresponding to unflipped time and yaw. -/
def sway (t a : K) (x : State K) : State K :=
  (x.1 + t, yaw a x.2.1, x.2.2)

/-- Unflipped yaw/time motion presented also as an isometry in physical
coordinates, potentially exchanging hemispheres. -/
def Sighting (e j : Bool) (i : Rotate.Iso) (t a : K) : Prop :=
  ∀ s x, i.pos (flip e (cart s x)) = flip j (cart s (sway t a x))

theorem sway_time (t : K) (x : State K) : sway t 0 x = x + (t,0,0) := by
  ext
  · rfl
  · rename_i j
    fin_cases j <;> simp [sway, yaw]
  · simp [sway]

theorem slide_time (t) (z : Param K) : slide t 0 z = later t z := by simp [slide, later]

theorem sway_zero (x : State K) : sway 0 0 x = x := by
  rw [sway_time]
  exact add_zero x

theorem slide_zero (z : Param K) : slide 0 0 z = z := by simp [slide]

def unflip (e : Bool) (x : K) : K := if e then -x else x

namespace Sighting

theorem az (e : Bool) (t a : K) : Sighting e e (.az t a) (unflip e t) (unflip e a) := by
  intro s x
  rw [Rotate.Iso.pos_az]
  cases e <;> funext i <;> fin_cases i <;> simp [flip, unflip, cart, sway, yaw] <;> ring

theorem rev (e : Bool) {i : Rotate.Iso} (hi : ∀ x, i.pos x = flip true x) :
    Sighting e (!e) i 0 0 := by
  intro s x
  rw [hi, sway_zero]
  cases e
  · rfl
  funext j; fin_cases j <;> simp [flip]

end Sighting
end

/-! ## Claims -/

section
variable [Grain] [Zoom]

/-- Prefixes back to hoist, parametrized in angular time. -/
def route (w : Copy) (z : Param K) : Set (Param K) :=
  {y | y.1 = z.1 ∧ y.2 ∈ Set.uIcc (hoist (K.real Grain.p) w (z.1 1)) z.2}

/-- Through a wing, the chart coordinates and the cylinder coordinates
match; the chart has the two-tier estimates and reports. -/
structure Arm [Request] [Design] [Forecast] [Block]
    (f : Studio) (b : Brochure) (w : Copy) (e : Bool) : Prop where
  cinch (v) : Cinch (f.rig b w e) (f.chart b w e v) (f.half b w e v)
  ready (v) : (f.chart b w e v).Ready (K.real Grain.p) w
    (b.hall.d ^ s 390) (b.hall.d ^ s 630)
  link {v} {l : Hy (Ledger ℝ)} : (b.ledger v).Link l →
    (f.chart b w e v).Link (K.real Grain.p) (f.chartRaw b.print l w e)
  lips {v v'} : |v - v'| ≤ 1 →
    (f.chart b w e v).Dist (K.real Grain.p) (f.chart b w e v')
      (b.hall.d ^ s 630 * |v - v'|)
  lifts : LiftsOn (Function.uncurry (f.chart b w e)) {q | q.2 ∈ band (K.real Grain.p)}
  /-- Analyticity through a location, when the nomination has this
  analyticity through all prefixes. Joint in spectator. -/
  wet {T : ℝ} {v : K} {z : Param K} : 0 ≤ T → z ∈ band (K.real Grain.p) →
    (∀ y ∈ route w z, Hol (Function.uncurry b.nom) (disc T (v, f.place b w e v y))) →
    let F := Function.uncurry (f.chart b w e)
    Hol F (disc T (v,z)) ∧ Set.MapsTo F (disc T (v,z)) (disc T (F (v,z)))
  head {z} : z ∈ Course.sheet (K.real Grain.p) → ∀ v,
    let a := (f.rig b w e).encode z
    (f.half b w e v).shot.head 0 a = (f.half b w e v).guide.heading a

variable [Request] [Design] [Forecast] [Block]

structure PairedView (f : Studio) (b : Brochure) (w : Copy) : Prop where
  arm (e) : Arm f b w e
  aligned (v) {e j a a'} :
    let g := f.half b w e v
    let h := f.half b w j v
    g.Visible a → h.Visible a' → g.win.pos a = h.win.pos a' →
      g.guide.heading a = h.guide.heading a'

/-- Across two tapes of a studio, even at different spectator parameters. -/
structure Compare (f : Studio) (b c : Brochure) (w : Copy) (v u : K) : Prop where
  drift (e t) : (f.chart b w e v).Dist (K.real Grain.p)
    ((f.chart c w e u).later t) (b.hall.d ^ s 630)
  /-- Chart agreement under motion, in fact at the germ. The germ
  helps with derivatives of inverse charts. -/
  follow {e j i t a z} :
    Sighting e j i t a → z ∈ band (K.real Grain.p) →
    (∀ y ∈ route w z, ∀ᶠ x in nhdsZ (f.place b w e v y),
      c.nom u (i.pos x) = i.m * b.nom v x * i.m.transpose) →
    ∀ᶠ y in nhdsZ z, f.chart c w j u (slide t a y) = sway t a (f.chart b w e v y)
  tip {e z} :
    b.toTicket = c.toTicket → z ∈ Course.sheet (K.real Grain.p) →
    (∀ y ∈ route w z, b.nom v =ᶠ[nhdsZ (f.place b w e v y)] c.nom u) →
    (f.half b w e v).Tip (f.half c w e u) ((f.rig b w e).encode z)

end

variable [Request] [Design] [Forecast] [Block] [Grain]
variable [Aperture] [Vista] [Bell] [Rider]

/-- Wall launcher claims through a province. -/
structure Lease [AlmanacTables] [Zoom] [Desk] [Calendar]
    (f : Studio) (p : Province) : Prop where
  pair {x : Stagebill} : x.OK p → ∀ w, PairedView f x.b w
  compare {x y : Stagebill} : x.OK p → y.OK p → ∀ w v u, Compare f x.b y.b w v u
  close {g : Ensemble} : g.OK p → g.pair → ∀ w e v,
    (f.chart g.y.b w e v).Close (K.real Grain.p) (f.chart g.z.b w e v)
      (g.y.b.slip.x * g.y.b.slip.page.v 216)

/-- Claiming a wall studio. -/
class Broker [Factory] [Margin] : Prop where
  lease [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} :
    Factory.booked → p.OK → Lease Factory.studio p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall
