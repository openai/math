module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch.ArchCanvas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Target
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEvent

/-!
# Hook and depth of the arch

Some scalar markers to use in building other layers, in particular
around a triple junction with an arch beam.

* The core profile (`coreK`) is persistent: it uses only the cap
  corner targets and the reference venue. We'll want it as a function
  on a latitude interval.
* `dustK` is dynamic. It measures depth in one beam of the arch
  (`d`).
* `Fastener`: ensures some geometry and analytic width to the
  markers.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra Set ZoomCalc Geod DSL Silo

variable [Request] [Design] [Forecast] [Block]

/-! ## Feeding the forge -/

section
variable {A : Type} [Field A] [LinearOrder A] [Hall.Scalar A]

/-- Angular scale of the cap in pocket coordinates. -/
def mouth (h : Hall A) : A := h.d ^ s 610

/-- With aim (v,z), put the target on the eastern cap. -/
def land (h : Hall A) (aim : A × A) : Vec4 A :=
  h.ann.chart (h.ann.pocket
    ![0, 0, mouth h ^ 2 * aim.1, h.ann.a * h.ann.offR + mouth h * aim.2])

def axis (h : Hall A) (aim : A × A) : Spot A :=
  let x := land h aim
  (x 3 / Hall.radius x, h.R x)

@[no_expose] def factor (h : Hall A) : A :=
  Classical.epsilon (fun z => 0 < z ∧ z^1000 = h.h)

omit [Request] [Design] [Forecast] [Block] [Hall.Scalar A] in
theorem factor_def (h : Hall A) :
    factor h = Classical.epsilon (fun z => 0 < z ∧ z^1000 = h.h) := Eq.refl _

def floorWith (h : Hall A) (g : Background A) (aim : Bool → A × A) : Forge A where
  S := h.s
  g := g
  d := h.d
  m := factor h
  up := axis h (aim true)
  down := axis h (aim false)

def raster (c : Card A) : A := c.hall.d ^ s 1000 / c.year.X ^ s 199

end

def floorRaw (c : Card ℝ) : Forge ℝ :=
  floorWith c.hall c.venue (Rim.target c)

def artifact (c : Card ℝ) : Product ℝ :=
  factory (floorRaw c) (raster c)

section
variable [Zoom]

def floor (h : Hall K) (g : Background K) : Forge K :=
  floorWith h g ((Rim.stone h).tip Rim.pen .east)

def floorK (c : Card K) : Forge K :=
  floor c.hall c.venue

def base (p : Province) : Forge K :=
  floor p.hall p.venue

end

/-! ## Markers available to other layers -/

def coreRaw (c : Card ℝ) : ℝ → ℝ := (artifact c).hook

def coreK [Zoom] (c : Card K) : K → K := (floorK c).hook

/-- Any copy's dust. -/
def paintRaw (c : Sheet ℝ) (i : Beam) : Vec4 ℝ → ℝ :=
  let e := (floorRaw c.toCard).easelRaw (artifact c.toCard).dial i
  Forge.writer (raster c.toCard) i e ((artifact c.toCard).pendant i.copy) c.nom

def dustRaw (c : Sheet ℝ) (south : Bool) := paintRaw c ⟨.d,south⟩

section
variable [Zoom]

def paintK (c : Sheet K) (i : Beam) :=
  (floorK c.toCard).dust i c.nom

def dustK (c : Sheet K) (south : Bool) :=
  paintK c ⟨.d,south⟩

def curbY : Set K := Icc 0.31 0.969

/-- Bounds for the radial profile. -/
structure Curb (y r r' : K) : Prop where
  value : r ∈ Icc 0.022 0.06
  low : y ≤ 0.38 → r ≤ 0.027
  mid : y ≤ 0.918 → r ≤ 0.0438
  high : 0.93 ≤ y → 0.041 ≤ r
  slope : r' ∈ Icc 0 1

end

/-! ## Guarantees -/

section
variable [Zoom] (y : Stagebill)
open AxK
open scoped Matrix

abbrev paper (v : K) : Sheet K :=
  ⟨shadowCard y.b.print, y.b.ledger v⟩

def sticker (south : Bool) (x : K × K4) :=
  dustK (paper y x.1) south x.2

structure Markers [AlmanacTables] [Desk] [Calendar] : Prop where
  hook : ModelsOn (coreK (shadowCard y.b.print)) (coreRaw y.b.print.card) curbY
  curb (x) : x ∈ curbY →
    let f := coreK (shadowCard y.b.print)
    Hol f (disc (Calendar.dw * s 607) x) ∧ Curb x (f x) (difZ f x 1)
  width (e) : UniformZ (Forge.boothCost Calendar.dw y.w) (sticker y e)
  lip (e x z) : |sticker y e x - sticker y e z| ≤ Cart.size (x-z) / y.b.hall.d ^ s 623
  render {v} {m : Hy (Ledger ℝ)} : (y.b.ledger v).Link m → ∀ e,
    Models (dustK (paper y v) e) (dustRaw ⟨y.b.print.card,m⟩ e)
  tick {v w t} : (∀ x, y.b.nom w (shiftT t x) = y.b.nom v x) →
    ∀ e x, sticker y e (w,shiftT t x) = sticker y e (v,x)
  spin {v w t z} : (∀ x, (rotM z)ᵀ * y.b.nom w (shiftT t (rot z x)) * rotM z = y.b.nom v x) →
    ∀ e x, sticker y e (w,shiftT t (rot z x)) = sticker y e (v,x)
  rev {v w} : (∀ x, revMᵀ * y.b.nom w (rev x) * revM = y.b.nom v x) →
    ∀ e x, sticker y (!e) (w,rev x) = sticker y e (v,x)

end

class Fastener [Aperture] [Vista] [Bell] [Rider] : Prop where
  markers [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {y : Stagebill} :
    p.OK → y.OK p → Markers y

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Arch
