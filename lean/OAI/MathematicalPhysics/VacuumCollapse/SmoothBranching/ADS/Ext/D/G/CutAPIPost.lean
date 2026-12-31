module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.CutAPIYard

/-!
# Transition waves: positive marker

One positive-wave profile on an annular actuator chord family. See ADS
`dann`, F.C2.
Important ingredients: the degree slotting grid inside a mask clock, a
vertex phase with detuning, optional ink (such as modulation for a
transaction), and a polarization/spreading factor.

* `Post` and `Post.badge`: distributing slot intervals of narrow pulses
* `Leaf`: wave choices
* `Yard.seed`: marker formula

The slot grid is affine and centered; for a frictionless lifted formula
we use a smooth note detector, correct modulo the pulse cutoff, built
from a gate and a companion wrapping function. The latter agrees with a
signed fractional part through an open gate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra DSL D.Geo DSL.Geo Head Lyre
open scoped Matrix
open Classical

variable [Request] [Design] [Forecast] {m : Menu}

/-- Together with the roll, sets the post schedule (slots on mask clocks). -/
structure Post (m : Menu) (R : Type) where
  /-- Inverse width, in slot-spacing units. -/
  cotton : Hue m → R

/-- A positive wave identification. -/
structure Leaf (m : Menu) where
  hue : Hue m
  pool : Pool m
  val : Fin 24

namespace Leaf

@[no_expose] instance (m : Menu) : Fintype (Leaf m) :=
  Fintype.ofEquiv (Hue m × Pool m × Fin 24)
    ⟨fun (h,p,i) => ⟨h,p,i⟩, fun e => (e.hue,e.pool,e.val),
      fun _ => rfl, fun _ => rfl⟩

variable (e : Leaf m)

def Valid : Prop := e.val ∈ vertexSet e.pool

/-- Designated vertex. -/
def gold : Bool := solo e.pool || e.val == 23

/-- Polarization choice. -/
def pol : Fin 2 :=
  match e.pool with
  | .solo _ => 0
  | .stress _ f => if f e.val then 1 else 0
  | .pole _ _ f => if f e.val then 1 else 0

variable {R : Type} [Field R]

def hard (n : R) : Hard m R :=
  Hard.strike e.pool (Label.single e.val 1) n

def tone [E.Size] (n : R) : Mode m R :=
  Yard.embed e.hue (Row.write (e.hard n, 0))

end Leaf

variable [Zoom]

namespace Post

/-- Slot weight bump. -/
def paint (x : K) : K :=
  K.smoothTransition (2 - x) * K.smoothTransition (2 + x)

/-- Signed distance to the chosen nearest turn. -/
def saw (x : K) : K := x - (IntK.exists_nearest x).choose

/-- A gate on a circle. -/
def gate (x : K) : K := paint (16 * saw x)

/-- A smooth version of the saw. -/
def wrap (x : K) : K := paint (4 * saw x) * saw x

/-! ## Slot formulas -/

variable (P : Post m K) (b : Roll m K) (h : Hue m) (p : Pool m) (ψ : K)

/-- Normalized detuning, with slot n and turn z. -/
def pin (n z : K) : K :=
  P.cotton h * (b.mesh h * (ψ - b.pool p - z) - n)

def beat : K := b.mesh h * wrap (ψ - b.pool p)

/-- Soft detector. -/
def note : K :=
  beat b h p ψ - wrap (beat b h p ψ)

/-- Slot weight. -/
def badge : K :=
  gate (ψ - b.pool p) * gate (beat b h p ψ) *
    paint (P.cotton h * wrap (beat b h p ψ)) *
    paint (b.plot h (note b h p ψ))

end Post

/-! ## The marker -/

/-- Optional modulation ink. -/
abbrev Ink (ρ : Type) := (ρ → K) → Launch K → K → KC

namespace Yard

variable {ρ : Type} (y : Yard m ρ)

def sprout (h : Hue m) (l : Launch K) : K :=
  K.smoothTransition (10 * (y.b.wing h).shine l - 8)

def pop (h : Hue m) (a : Coord K) : K :=
  K.smoothTransition (10 * (y.b.wing h).canvas a - 5)

def tint (h : Hue m) (a : Coord K) : K :=
  y.sprout h a.1 * y.pop h a * y.kit.cut ((y.b.chart h).pos a)

variable (P : Post m K) (e : Leaf m)

def emblem (a : Coord K) : KM :=
  y.kit.badge e.hue (y.b.vel e.pool e.val) e.pol a

def brace (a : Coord K) : KM :=
  (y.tint e.hue a : KC) • y.emblem e a

/-- Vertex phase in radians with wind. -/
def gust (σ : ρ → K) (a : Coord K) (n : K) : K :=
  y.b.pen e.hue e.pool e.val 1 n (y.packet e.hue σ a)

variable [E.Size] (I : Ink ρ)

/-- The scalar oscillation and slot amplitude. -/
def flag (θ : Mode m K) (σ : ρ → K) (a : Coord K) : KC :=
  let ψ := θ (clock e.hue .mask) + y.psi e.hue σ a.1
  let n := Post.note y.b e.hue e.pool ψ
  (P.badge y.b e.hue e.pool ψ : KC) * I σ a.1 (y.b.plot e.hue n) *
    KC.phase (y.gust e σ a n) * KC.wave (e.tone n ⬝ᵥ θ)

def pixel (θ : Mode m K) (σ : ρ → K) (a : Coord K) : KM :=
  y.flag P e I θ σ a • y.brace e a

/-- The positive marker, on spacetime. -/
def seed : Mode m K × (ρ → K) × K4 → KM :=
  fun z =>
    let c := y.b.chart e.hue
    flare 5 (c.pad z.2.2) • ∑ j,
      (c.share j z.2.2 : KC) • y.pixel P e I z.1 z.2.1 (c.back j z.2.2)

end Yard

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
