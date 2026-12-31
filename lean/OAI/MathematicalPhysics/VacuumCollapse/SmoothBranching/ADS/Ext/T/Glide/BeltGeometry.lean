module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Belt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Regular
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDefs
public import Mathlib.Analysis.Matrix.Normed

/-!
# Geometry of the meridian coordinates on the glider lanes

Shared estimates for the tori construction in ADS (`tglide` and
`tprivate`): the conversion from Cartesian to meridian coordinates
is very close in derivative to a projection in a moving frame.
We work both at the block zoom and for scales in other scenarios.
For the maps and units see `Belt`.

* `Regular w` records the coordinate dictionary, including
  analytic estimates and transfer properties, as well as a few
  quantitative smallness bounds. Here w charges the unit of
  length of the lane.
* `Geometry` supplies it whenever the scales are sufficiently small.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc ZoomCalc.Cart Ultra Stage
open scoped Matrix Matrix.Norms.Elementwise

variable [Request] [Design] [Block] [Ridge] [Loop]

namespace BeltR
variable (b : BeltR)

def send4 (q : V 4) : V 4 := b.send (q 0) (q 1) (bot2 q)
def frame4 (q : V 4) : Mat 4 4 := b.frame (q 0) (q 1) (bot2 q)

end BeltR

namespace Belt

section
variable [Zoom] (b : Belt)

/-- From the four lane coordinates to Cartesian. -/
def send4 (q : KV 4) := b.send (q 0) (q 1) (bot2 q)
def frame4 (q : KV 4) := b.frame (q 0) (q 1) (bot2 q)

def patch : Set (KV 4) := {q | size (bot2 q) ≤ 20}

/-- An ambient Cartesian region in which we can find the meridian
coordinates. Avoid the axis: beware `AxK.latitude` is set to zero there.
The implication 'small find implies in patch' must be restricted. -/
def room : Set (KV 4) :=
  {X | |AxK.srad X - 3| ≤ 0.5 ∧ 2 ≤ AxK.cylrad X}

/-- Ambient polar meridian coordinates. -/
def target : Set (KV 2) := {p | |p 0 - 3| ≤ 0.5 ∧ |p 1| ≤ 2}

def mirror (z : KV 2) : KV 2 := vec2 (z 0) (-z 1)

def signM : KMat 4 4 := Matrix.diagonal (vec4 (-1) (-1) 1 (-1))

/-- Leading-order projection of Cartesian vectors onto the meridian axes. -/
def gold (y : K) (v : KV 4) : KV 2 :=
  vec2 (K.real (√3) * (y.cos * v 1 + y.sin * v 2)) (v 3)

/-- Reading the dictionary from the real counterparts.
Used given a `Link`. -/
structure Transfer (r : Hy BeltR) : Prop where
  send : ModelsOn b.send4 r.send4 patch
  frame : ModelsOn b.frame4 r.frame4 patch
  toPolar : ModelsOn b.toPolar r.toPolar {z | size z ≤ 20}
  ofPolar : ModelsOn b.ofPolar r.ofPolar target
  find : ModelsOn b.find r.find room

  send_tame : TameZ r.send4 patch
  frame_tame : TameZ r.frame4 patch
  toPolar_tame : TameZ r.toPolar {z : KV 2 | size z ≤ 20}
  ofPolar_tame : TameZ r.ofPolar target
  find_tame : TameZ r.find room

/-- Regularity and geometry for a single lane at a given zoom. -/
structure Regular (w : ℝ) : Prop where
  w_nonneg : 0 ≤ w
  len_price : ExactPrice w b.len
  len_pos : 0 < b.len
  len_le : b.len ≤ 0.000001
  rad_near : |b.mag.rad - 3| ≤ 0.000001

  box_small {z} : z ∈ b.box → size z < 2
  box_disc {z} : z ∈ b.box → disc 0 z ⊆ b.box

  toPolar_mem {z} : size z ≤ 20 → b.toPolar z ∈ target
  ofPolar_toPolar {z} : size z ≤ 20 → b.ofPolar (b.toPolar z) = z
  toPolar_ofPolar {p} : |p 0 - 3| ≤ 0.5 → b.toPolar (b.ofPolar p) = p
  toPolar_near {z} : size z ≤ 20 → size (b.toPolar z - vec2 3 0) ≤ 0.000001
  toPolar_bound {z} : size z ≤ 20 → size (b.toPolar z - vec2 b.mag.rad 0) ≤
    b.mag.D * K.real (|Loop.r b.lane| + 20 * Loop.L b.lane)
  scaleR_bounds {z} : size z ≤ 20 → b.mag.scaleR (b.x z 0) ∈ Set.Icc 0.574 0.581
  toPolar_hasDifZ {z} : size z ≤ 20 → ∀ v,
    HasDifZ b.toPolar z v (b.len • (b.mag.merJac (b.x z) *ᵥ v))

  room_of_near {X} : |AxK.srad X - 3| ≤ 0.05 → |X 3| ≤ 0.05 → X ∈ room
  polar_mem (t y) {z} : size z ≤ 20 → b.polar t y z ∈ AxK.polarDom
  send_mem (t y) {z} : size z ≤ 20 → b.send t y z ∈ room
  srad_send (t y) {z} : size z ≤ 20 → AxK.srad (b.send t y z) = b.toPolar z 0
  latitude_send (t y) {z} : size z ≤ 20 → AxK.latitude (b.send t y z) = b.toPolar z 1
  find_send (t y) {z} : size z ≤ 20 → b.find (b.send t y z) = z

  send_find {X} : |AxK.srad X - 3| ≤ 0.5 → 0 < AxK.cylrad X →
    ∃ t y, b.send t y (b.find X) = X
  send_near (t y) {z} : size z ≤ 20 →
    |AxK.srad (b.send t y z) - 3| ≤ 0.000001 ∧
    |AxK.cylrad (b.send t y z) - 3| ≤ 0.000001 ∧
    |b.send t y z 3| ≤ 0.000001
  ridge (t y) {z} : size z ≤ 20 →
    |(AxK.srad (b.send t y z) - 3) / b.mag.s - 1/200| ≤ 0.000001

  send_hasDifZ {q} : q ∈ patch → ∀ v,
    HasDifZ b.send4 q v (b.jac (q 0) (q 1) (bot2 q) *ᵥ v)
  jac_send {q} : q ∈ patch → Glide.jac b.send4 q = b.jac (q 0) (q 1) (bot2 q)
  jac_zero (t y z i) : b.jac t y z i 0 = AxK.dt i
  jac_one (t y z i) : b.jac t y z i 1 = AxK.axis (b.send t y z) i
  jac_mer (t y z i j) : 2 ≤ j → b.jac t y z i j = b.len * b.frame t y z i j
  frame_zero (t y z i) : b.frame t y z i 0 = K.real (√3) * AxK.dt i
  frame_one (t y z i) : b.frame t y z i 1 = AxK.axis (b.send t y z) i / 3
  axis_bound (t y) {z} : size z ≤ 20 → size (AxK.axis (b.send t y z)) ≤ 4

  frame_bound (t y) {z} : size z ≤ 20 → size (b.frame t y z) ≤ 2
  frame_mer (t y) {z} : size z ≤ 20 → ∀ i,
    |b.frame t y z i 2| ≤ 0.9 ∧ |b.frame t y z i 3| ≤ 1.1
  frame_det (t y) {z} : size z ≤ 20 → ExactPrice 0 (b.frame t y z).det
  frame_inv (t y) {z} : size z ≤ 20 → Limited ((b.frame t y z)⁻¹)

  send_rev (t y z) : b.send (-t) (-y) (mirror z) = AxK.rev (b.send t y z)
  send_shift (dt dy t y z) :
    b.send (t+dt) (y+dy) z = AxK.rot dy (AxK.shiftT dt (b.send t y z))
  frame_rev (t y z) : b.frame (-t) (-y) (mirror z) = AxK.revM * b.frame t y z * signM
  frame_shift (dt dy t y z) :
    b.frame (t+dt) (y+dy) z = AxK.rotM dy * b.frame t y z

  send_lip (t y t' y') {z z'} : size z ≤ 20 → size z' ≤ 20 →
    size (b.send t y z - b.send t' y' z') ≤
      5 * max |t-t'| |y-y'| + 2 * b.len * size (z-z')
  find_difZ (t y) {z} : size z ≤ 20 → ∀ v,
    size (b.len • difZ b.find (b.send t y z) v - gold y v) ≤ 0.00001 * size v
  find_est (t y) {z v} : size z ≤ 20 → size v ≤ 1000 * b.len →
    size (b.len • (b.find (b.send t y z + v) - z) - gold y v) ≤ 0.00001 * size v

  send_disc {q} : q ∈ patch → disc w (b.send4 q) ⊆ b.send4 '' disc 0 q
  area_disc {X} : X ∈ b.area → disc w X ⊆ b.area

  send_rate : ShiftRate 0 patch b.send4
  frame_rate : Rate 0 patch b.frame4
  toPolar_rate : Rate 0 {z | size z ≤ 20} b.toPolar

  ofPolar_adapted : Adapted 0 target b.ofPolar
  ofPolar_price : ∀ p ∈ target, ∀ q ∈ disc 0 p, Price (-w) (b.ofPolar q)
  find_adapted : Adapted 0 room b.find
  find_price : ∀ X ∈ room, ∀ Y ∈ disc 0 X, Price (-w) (b.find Y)
  find_rate : Rate w room b.find

  transfer {r} : b.Link r → b.Transfer r

end

class Geometry : Prop where
  small : ∃ δ : ℝ, 0 < δ ∧ ∀ [Zoom] (b : Belt) (v : ℝ),
    b.mag.Valid v → b.mag.ε ≤ K.real δ → b.Regular (v * DVal)
  base [Zoom] (l : Lane) : (Belt.base l).Regular DVal

end Belt

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide
