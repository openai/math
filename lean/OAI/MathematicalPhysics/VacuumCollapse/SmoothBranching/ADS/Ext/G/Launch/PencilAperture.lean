module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.PencilPassage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.PencilStrand

/-!
# The pencil at launch: interface for the cell charts

Reflecting proof (ADS ggeo pencil proposition and gend launch).

Here a pencil has two levels:

* Through one pulse, on each leg, with both the dial and the phase
  stamp as parameters. A pair of charts inverse to each other,
  the optical identities, and the near roundness of the normalized
  screen metric (also with one derivative). Palette invariance.
* At the rounded metric also a global pencil (`WireCore`), whose
  agreement on pulses is specified here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc AxK Wave Wave.Pr Screen
open scoped Matrix

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens]
variable [Shade]

variable [Wire]

namespace Wire

/-- Optical function in macroscopic units. -/
def u (σ : Bool) : Cell K :=
  fun z θ x => Pulse.pitch * (change σ true z θ x 0)

def grad (σ : Bool) : Cell (KV 4) :=
  fun z θ x i => difZ (u σ z θ) x (Pi.single i 1)

/-- Ruling direction (using the compactified metric). -/
def ray (σ : Bool) : Cell (KV 4) :=
  fun z θ x => (Lab.stamp Dress.speed.ν (Dress.g z) θ x)⁻¹ *ᵥ grad σ z θ x

def speed (σ : Bool) : Cell K :=
  fun z θ x => dr x ⬝ᵥ ray σ z θ x

/-- Tangential projection at a label. -/
def tang (a : KV 4) (v : KV 3) : KV 3 :=
  v - (v ⬝ᵥ sdir a) • sdir a

/-- Angular variation divided by `sin χ`. -/
def screen (σ : Bool) (v : KV 3) : Cell (KV 4) :=
  fun z θ a =>
    (KSph.factor (ksp a))⁻¹ • difZ (change σ false z θ) a (ktx 0 (tang a v))

/-- Pullback screen metric. -/
def gram (σ : Bool) (v w : KV 3) : Cell K :=
  fun z θ a =>
    let g := Lab.stamp Dress.speed.ν (Dress.g z) θ (change σ false z θ a)
    screen σ v z θ a ⬝ᵥ (g *ᵥ screen σ w z θ a)

/-- Stamp to use on translating a chord by `j * π`. -/
def onTurn (j : K) : Phase :=
  (j * K.pi) • Dress.speed.ν + j • Phase.deck

end Wire

/-- Single-leg conditions (one sign, dial setting and stamp). -/
structure Aperture (σ : Bool) (z : Dial) (θ : Phase) : Prop where
  maps {space x} : (θ,x) ∈ rect σ space z →
    (θ, Wire.change σ space z θ x) ∈ rect σ (!space) z
  rad {space x} : (θ,x) ∈ rect σ space z →
    srad (Wire.change σ space z θ x) = srad x
  inverse {space x} : (θ,x) ∈ rect σ space z →
    Wire.change σ (!space) z θ (Wire.change σ space z θ x) = x
  wall (space) (q : K) (n : KS2) : Price 0 q →
    Wire.change σ space z θ (pack σ space z q θ Pulse.wallAngle n) =
      pack σ (!space) z q θ Pulse.wallAngle n
  offset {space x} : (θ,x) ∈ rect σ space z →
    Price 1000 (off σ (!space) z θ (Wire.change σ space z θ x) - off σ space z θ x)
  null {x} : (θ,x) ∈ rect σ true z →
    difZ (Wire.change σ true z θ) x (Wire.ray σ z θ x) =
      Wire.speed σ z θ x • dr (Wire.change σ true z θ x)
  gradient {x} : (θ,x) ∈ rect σ true z →
    Price 1000 (Wire.grad σ z θ x - Passage.approx σ x)
  speed {x} : (θ,x) ∈ rect σ true z →
    Price 1000 (Wire.speed σ z θ x + KSph.sign σ / KSph.factor (ksp x))
  gram {a v w} : (θ,a) ∈ rect σ false z → Price 0 v → Price 0 w →
    Price 1000 (Wire.gram σ v w z θ a - Wire.tang a v ⬝ᵥ Wire.tang a w)
  gram_euler {a v w} : (θ,a) ∈ rect σ false z → Price 0 v → Price 0 w →
    Price 1000 (difZ (Wire.gram σ v w z θ) a (srad a • dr a))

/-- Interface for the cell charts of the pencil. -/
class WireOK : Prop where
  leg (σ z θ) : Vol z → Aperture σ z θ
  pull {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    (σ space) (f : Cell A) : Strung σ (!space) f →
    Strung σ space (fun z θ x => f z θ (Wire.change σ space z θ x))
  agrees (σ : Bool) (j : K) (hj : IntK j) (η : K) (v : KV 3) : |η| ≤ 6 →
    ktx η v ∈ Passage.shell →
    Wire.pen.P σ (ktx (KSph.sign σ * (K.pi / 2) + j * K.pi + Pulse.pitch * η) v) =
      Wire.change σ false Dress.z₀ (Wire.onTurn j) (ktx η v) + (j * K.pi) • dt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch
