module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Story

/-!
# The winding polar cap and its interfaces with the wall layer: low data

ADS rgeo (relay geometry), rell (polar cap). At either pole,
use gnomonic coordinates: in particular this makes the great circles,
which model pencil rays in projection, straight lines. Here we set up
coordinates in which the joining region has simple estimates, and
formulate the data we'll take from the wall layer.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open Ultra ZoomCalc Set
open scoped Matrix

abbrev V2 (A : Type) := Fin 2 → A
abbrev V4 (A : Type) := Fin 4 → A

/-- Spin and grain scales and choice of cap.
We take both caps in reversed or unreversed coordinates according to
the cap; thus the chart at either cap is like the chart at the north cap. -/
structure Bay (A : Type) where
  s : A
  p : A
  e : A
  south : Bool

/-- Basic elementary functions, for formulas used on reals or zooms. -/
structure Tools (A : Type) where
  rt : A → A
  sin : A → A
  cos : A → A
  rise : A → A

def plain : Tools ℝ := ⟨Real.sqrt, Real.sin, Real.cos, Real.smoothTransition⟩
def gloss [Zoom] : Tools K := ⟨K.sqrt, K.sin, K.cos, K.smoothTransition⟩

section Coordinates
variable {A : Type}

def put (t x : A) (y : V2 A) : V4 A := ![t, x, y 0, y 1]

/-- The scaled chart uses coords `(t,x,y)`, indexed 0/1/2:3. -/
def y (b : V4 A) : V2 A := ![b 2, b 3]

variable [Field A]

/-- Scaled radial location of slab center, in photon-scale coordinates. -/
def rp : A := 0.116

def J (y : V2 A) : V2 A := ![-y 1, y 0]

/-- `true` for the minus copy of the wall (owns upper polar interface). -/
def bitSign (minus : Bool) : A := if minus then -1 else 1

def Tools.norm (o : Tools A) (y : V2 A) : A := o.rt (y ⬝ᵥ y)

def Tools.secant (o : Tools A) (q : V2 A) : A := o.rt (1 + q ⬝ᵥ q)

def Tools.radius (o : Tools A) (z : V4 A) : A :=
  o.rt (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2)

namespace Bay
variable (B : Bay A)

/-- Slab scale `ep`. -/
def h := B.e * B.p

def R (x : A) := rp + B.h * x

def r (x : A) := 3 + B.s * B.R x

def orient (b : V4 A) : V4 A :=
  if B.south then ![-b 0, b 1, -b 2, -b 3] else b

/-- The unscaled cap coordinates are `(t,r,q)`, with physical radius. -/
def cartesian (o : Tools A) (t r : A) (q : V2 A) : V4 A :=
  let u := r / o.secant q
  B.orient ![t, u * q 0, u * q 1, u]

/-- The scaled chart uses `r = 3 + s (rp + e p x)`, `q = p y`. -/
def cart (o : Tools A) (b : V4 A) : V4 A :=
  B.cartesian o (b 0) (B.r (b 1)) (B.p • y b)

def gno (z : V4 A) : V2 A :=
  let w := B.orient z
  ![w 1 / w 3, w 2 / w 3]

def xcoord (o : Tools A) (z : V4 A) : A := ((o.radius z - 3) / B.s - rp) / B.h

/-- Back to scaled chart. -/
def cap (o : Tools A) (z : V4 A) : V4 A :=
  put (B.orient z 0) (B.xcoord o z) (B.p⁻¹ • B.gno z)

/-- Normalize a velocity, from `(t,r,q)` to `(t,x,y)`. -/
def scale (v : V4 A) :=
  put (v 0) (v 1 / (B.s * B.h)) (B.p⁻¹ • y v)

def unscale (v : V4 A) :=
  put (v 0) (B.s * B.h * v 1) (B.p • y v)

/-- Cartesian velocity with given components `v` in the unscaled basis. -/
def velocity (o : Tools A) (b v : V4 A) : V4 A :=
  let q := B.p • y b
  let k := o.secant q
  let u := B.r (b 1) / k
  let du := v 1 / k - (u / k^2) * (q ⬝ᵥ y v)
  B.orient ![v 0, du * q 0 + u * v 2, du * q 1 + u * v 3, du]

end Bay
end Coordinates

section
variable [Zoom]

/-- Scaled transverse radius. -/
def a (b : V4 K) := gloss.norm (y b)

def trench : Set (V4 K) := {b | |b 1| ≤ 1 ∧ a b ∈ Icc 0.15 0.72}

/-- Slab arm where this copy wins, away from middle. -/
def owns (minus : Bool) (b : V4 K) : Prop :=
  bitSign minus * b 1 ≤ -0.2

end

/-! ## Wall input

The Wall layer supplies data under the spinning cap, on an annulus.
In the scaled coordinates, our main needs here are:

* a smooth version `w` of Wall depth (in units of `p`);
* a conveniently scaled version `F` of its differential;
* the Wall heading `H` (in transverse projection).

We keep `F` explicit because we'll want to work with one more derivative:
but for this scaled normal, that can be estimated using just some special
mixed second derivatives of Wall trajectories.
-/

/-- Input from one cap, both Wall copies. Argument `minus` is
`true` for the copy owning the upper interface. Other argument
is a point in our scaled chart. -/
structure Conduit (A : Type) where
  w : Bool → V4 A → A
  F : Bool → V4 A → V4 A
  H : Bool → V4 A → V2 A

variable [Zoom]
open ZoomCalc.Cart (size)

/-- First-order error bound for functions against explicit profiles.
Applied pointwise. -/
structure Error {X : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    (f f₀ : V4 K → X) (b : V4 K) (δ : K) : Prop where
  val : size (f b - f₀ b) ≤ δ
  dif (v : V4 K) (small : size v ≤ 1) : size (difZ f b v - difZ f₀ b v) ≤ δ

namespace Conduit
variable (c : Conduit K)

/-- Angular component as Killing weight (should be very small). -/
def yaw (m : Bool) (b : V4 K) : K :=
  c.F m b ⬝ᵥ put 0 0 (J (y b))

structure GoodAt (B : Bay K) (m : Bool) (b : V4 K) : Prop where
  hol_w : HolAt (c.w m) b
  hol_F : HolAt (c.F m) b
  hol_H : HolAt (c.H m) b
  depth : Error (c.w m) (fun b => a b - 0.25) b 0.00001
  normal : ∃ d ∈ Icc (1 : K) 8, ∀ v, difZ (c.w m) b v = d * (c.F m b ⬝ᵥ v)
  field : Error (c.F m) (fun b => put 0 0 (y b)) b 0.00001
  unit : c.H m b ⬝ᵥ c.H m b = 1
  heading : Error (c.H m) (fun b => (-bitSign m / a b) • J (y b)) b 0.00001
  win : owns m b → c.w (!m) b + B.p ^ 20 ≤ c.w m b
  slope : owns m b → B.p ^ 2 ≤ bitSign m * c.F m b 1
  time : Error (fun b => c.F m b 0) (fun _ => 0) b (B.s ^ 10)
  compass : Error (c.yaw m) (fun _ => 0) b (B.s ^ 10)

structure Good (B : Bay K) : Prop where
  lifts_w (m) : LiftsOn (c.w m) trench
  lifts_F (m) : LiftsOn (c.F m) trench
  lifts_H (m) : LiftsOn (c.H m) trench
  point (m) (b) : b ∈ trench → c.GoodAt B m b

/-- Data used for the sticker and launching. -/
structure Link (r : Hy (Conduit ℝ)) : Prop where
  w (m) : ModelsOn (c.w m) (r.w m) trench
  F (m) : ModelsOn (c.F m) (r.F m) trench

end Conduit

end

open Ultra ZoomCalc

/-- Wall data to feed into the polar geometry. The last argument is
the south-cap flag. -/
class Intake [Request] [Design] [Forecast] where
  raw : Print → Ledger ℝ → Bool → Conduit ℝ
  zoom [Zoom] : Hy Print → Ledger K → Bool → Conduit K

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole
