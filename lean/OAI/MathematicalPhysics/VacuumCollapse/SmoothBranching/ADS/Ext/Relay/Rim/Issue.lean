module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Paint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Weft.RimWeft
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Target
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoDial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterLeaflet

/-!
# Parameters for cap staves

Choose indices, lengths, rounding. Each seat gives one slot in zoning,
each north/south pair gives one color (one stave). Length scales are
chosen according to the relay geometry (ADS rgeo). See `Issue.piece`
for the painted congruence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open DSL Ultra ZoomCalc T.Glide Weft

/-! ## Colors and slots -/

namespace Seat

def num (i : Seat) : Fin 6 :=
  match i.band, i.gate with
  | .left, .east => 0
  | .mid, .east => 1
  | .right, .east => 2
  | .left, .west => 3
  | .mid, .west => 4
  | .right, .west => 5

def ofNum (k : ℕ) (e : Bool) : Seat :=
  match k%6 with
  | 0 => ⟨.east,e,.left⟩
  | 1 => ⟨.east,e,.mid⟩
  | 2 => ⟨.east,e,.right⟩
  | 3 => ⟨.west,e,.left⟩
  | 4 => ⟨.west,e,.mid⟩
  | _ => ⟨.west,e,.right⟩

def slot (i : Seat) : ℕ := i.num.val + (if i.south then 6 else 0)

def ofSlot (n : ℕ) : Seat := ofNum n (decide (6 ≤ n))

def slots := Finset.range 12

@[simp] theorem slot_mem (i : Seat) : i.slot ∈ slots :=
  Finset.mem_range.mpr (by unfold slot; split <;> omega)

@[simp] theorem ofSlot_slot (i : Seat) : ofSlot i.slot = i := by
  rcases i with ⟨_|_, _|_, _|_|_⟩ <;> rfl

theorem slot_ofSlot {n : ℕ} (h : n ∈ slots) : (ofSlot n).slot = n := by
  have := Finset.mem_range.mp h
  interval_cases n <;> rfl

variable [Request] [Design]

set_option exponentiation.threshold 4100 in
theorem colors_ge : 6 ≤ c 50 :=
  calc
    6 ≤ 2^4096 := le_trans (by decide : 6 ≤ 2^3) (Nat.pow_le_pow_right (by decide) (by decide))
    _ ≤ _ := (Slot.base_step Request.k).le.trans (c_start (by decide))

def color (i : Seat) : Year.Color := Fin.castLE colors_ge i.num
def cell (i : Seat) : Year.Cell := ⟨3, i.color⟩

def ofColor (f : Year.Color) (e : Bool) : Seat := ofNum f.val e

def colors : Finset Year.Color := Finset.univ.filter (fun f => f.val < 6)

@[simp] theorem color_mem (i : Seat) : i.color ∈ colors :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.num.isLt⟩

@[simp] theorem ofColor_color (i : Seat) : ofColor i.color i.south = i := by
  rcases i with ⟨_|_,_,_|_|_⟩ <;> rfl

theorem color_ofColor {f : Year.Color} (h : f ∈ colors) (e : Bool) :
    (ofColor f e).color = f := by
  rcases f with ⟨f,hf⟩
  have : f < 6 := (Finset.mem_filter.mp h).2
  interval_cases f <;> rfl

@[simp] theorem south_ofColor (f : Year.Color) (e : Bool) : (ofColor f e).south = e := by
  unfold ofColor ofNum
  split <;> rfl

end Seat

variable {A : Type} [Field A]

/-! ## Lattice for knitting

We use a lattice including Cartesian time and chart longitude
(in units of a full turn; northern picture).
-/

namespace Stone
variable (m : Stone A) (k : Kit A)

def lattice : Matrix (Fin 3) (Fin 3) A :=
  let f := m.b.pocketUnit / (2*k.pi)
  Matrix.diagonal ![m.b.red * f, f / 3, 1]

def mask [D.Geo.Roots A] (i : Seat) (t ratio : A) : Launch A :=
  let r := ratio * m.b.pocketUnit * (2*k.pi)
  ![r / m.b.red, 3*r * m.aim k i t 1, 0]

end Stone

/-! ## A year's parameters -/

variable [Request] [Design] [Forecast]

structure Issue (A : Type) where
  m : Stone A
  y : Leaflet A
  dial : D.Dial A
  /-- The larger tide, used in the lower crop. Also serves as band.
  In the other crops we'll use the H diameter. -/
  flood : A

namespace Issue

def fromHall [Block] (a : Hall A) (y : Leaflet A) (d : D.Dial A) : Issue A :=
  ⟨stone a, y, d, a.d ^ s 630⟩

variable (u : Issue A)

def tide : Crop → A
  | .lower => u.flood
  | _ => u.dial.Hdiam

def tau (i : Seat) : A :=
  u.y.tau i.cell

def pane (k : Palette A) (i : Seat) (g : Geod.Background A) : Pane A where
  m := u.m
  k := k
  i := i
  t := u.dial.Δ^2
  g := g
  tau := u.tau i

variable [D.Geo.Roots A]

def piece (k : Palette A) (i : Seat) (c : Crop) (g : Geod.Background A) : Piece A where
  toPane := u.pane k i g
  h := u.m.height k (u.tau i) i
  gap := u.dial.Δ
  tide := u.tide c

def thread (k : Palette A) (i : Seat) : Knitting A where
  frame := u.m.lattice k.toKit
  mask := u.m.mask k.toKit i (u.dial.Δ^2) (u.y.ratio i.cell)
  mesh := u.y.mesh i.cell

def swatch (u : Issue ℝ) (i : Seat) : Palette ℝ := colors (u.tau i)

def spoolRaw (u : Issue ℝ) (i : Seat) : Knitting ℝ :=
  u.thread (u.swatch i) i

end Issue

/-- Parameters used for an actual year in a zoom. The pattern
choice fixes the rounding in accordance with the raw parameters. -/
structure Annual [Zoom] where
  u : Issue K
  pattern : Seat → Pattern K

def Annual.read [Zoom] (u : Issue K) (u' : Hy (Issue ℝ)) : Annual :=
  ⟨u, fun i => woven (u'.spoolRaw i)⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim
