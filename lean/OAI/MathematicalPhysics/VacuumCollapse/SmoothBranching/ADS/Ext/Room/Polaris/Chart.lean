module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxialK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom

/-!
# The chart used at polar renewals

The last coordinate of `pt` is (actual) radius; at `b=false` time
is `τ=t/√27` so the leading tangential metric is nine times the
standard cylinder metric in gnomonic coordinates. The other cap
uses reversed coordinates to preserve Kerr expressions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Cal
open scoped Matrix

variable [Zoom]

def q (y : KV 4) : KV 2 := fun i => y i.castSucc.succ
def pt (τ : K) (x : KV 2) (r : K) : KV 4 := vec4 τ (x 0) (x 1) r

def factor (x : KV 2) : K := (K.sqrt (1 + x ⬝ᵥ x))⁻¹
def unit (x : KV 2) : KV 3 := factor x • vec3 (x 0) (x 1) 1
def isom (b : Bool) : KV 4 → KV 4 := if b then AxK.rev else id
def embed (b : Bool) (y : KV 4) : KV 4 :=
  isom b (ktx (K.sqrt 27 * y 0) (y 3 • unit (q y)))
def coords (b : Bool) (x : KV 4) : KV 4 :=
  let p := isom b x
  vec4 (p 0 / K.sqrt 27) (p 1 / p 3) (p 2 / p 3) (AxK.srad p)

def sign (b : Bool) : K := if b then -1 else 1

def dUnit (x v : KV 2) : KV 3 :=
  factor x • vec3 (v 0) (v 1) 0 - ((factor x)^2 * (x ⬝ᵥ v)) • unit x

def dEmbed (b : Bool) (y v : KV 4) : KV 4 :=
  isom b (ktx (K.sqrt 27 * v 0)
    (v 3 • unit (q y) + y 3 • dUnit (q y) (q v)))

@[simp] theorem q_pt (t : K) (x : KV 2) (r : K) : q (pt t x r) = x := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem pt_q (y : KV 4) : pt (y 0) (q y) (y 3) = y := by
  funext i
  fin_cases i <;> rfl

@[simp] theorem pt_0 (t : K) (x : KV 2) (r : K) : pt t x r 0 = t := rfl

@[simp] theorem pt_3 (t : K) (x : KV 2) (r : K) : pt t x r 3 = r := rfl

class Book : Prop where
  factor_pos [Zoom] (x : KV 2) : 0 < factor x
  factor_sq [Zoom] (x : KV 2) : (factor x)^2 = (1 + x ⬝ᵥ x)⁻¹
  dot_unit [Zoom] (x : KV 2) : unit x ⬝ᵥ unit x = 1
  isom_isom [Zoom] (b) (x : KV 4) : isom b (isom b x) = x
  embed_zero [Zoom] (b) (y : KV 4) : embed b y 0 = sign b * K.sqrt 27 * y 0
  embed_shift [Zoom] (b) (y : KV 4) (t : K) :
    embed b (AxK.shiftT t y) = AxK.shiftT (sign b * K.sqrt 27 * t) (embed b y)
  srad_embed [Zoom] (b) {y : KV 4} (hy : 0 ≤ y 3) : AxK.srad (embed b y) = y 3
  coords_r [Zoom] (b) (x : KV 4) : coords b x 3 = AxK.srad x
  coords_shift [Zoom] (b) (x : KV 4) (t : K) :
    coords b (AxK.shiftT t x) = AxK.shiftT (sign b * t / K.sqrt 27) (coords b x)
  coords_embed [Zoom] (b) {y : KV 4} (hy : 0 < y 3) : coords b (embed b y) = y
  embed_coords [Zoom] {b} {x : KV 4} (hx : 0 < isom b x 3) : embed b (coords b x) = x

  price_factor [Zoom] (x : KV 2) : Price 0 (factor x)
  low_factor [Zoom] {x : KV 2} : Price 0 x → Low 0 (factor x)
  price_unit [Zoom] (x : KV 2) : Price 0 (unit x)
  hol_factor [Zoom] (x : KV 2) : Hol factor (disc 0 x)
  hol_unit [Zoom] (x : KV 2) : Hol unit (disc 0 x)
  hol_embed [Zoom] (b) (y : KV 4) : Hol (embed b) (disc 0 y)
  hol_coords [Zoom] (b) {x : KV 4} : Low 0 (x 3) → Hol (coords b) (disc 0 x)
  price_embed_sub [Zoom] {p} (b) {w y : KV 4} :
    Price 0 (y 3) → Price p (w - y) → Price p (embed b w - embed b y)
  price_coords_sub [Zoom] {p} (b) {x z : KV 4} :
    Low 0 (x 3) → Low 0 (z 3) → Price 0 (ksp x) →
    Price p (z - x) → Price p (coords b z - coords b x)

  dif_factor [Zoom] (x v : KV 2) : difZ factor x v = -(factor x)^3 * (x ⬝ᵥ v)
  dif_unit [Zoom] (x v : KV 2) : difZ unit x v = dUnit x v
  dif_embed [Zoom] (b) (y v : KV 4) : difZ (embed b) y v = dEmbed b y v
  jac_embed [Zoom] (b) (y v : KV 4) : Jac (embed b) y *ᵥ v = dEmbed b y v
  det_embed [Zoom] (b) (y : KV 4) :
    (Jac (embed b) y).det = sign b * K.sqrt 27 * (y 3)^2 * (factor (q y))^3
  hol_jac_embed [Zoom] (b) (y : KV 4) : Hol (Jac (embed b)) (disc 0 y)
  price_jac_embed [Zoom] (b) {y : KV 4} : Price 0 (y 3) → Price 0 (Jac (embed b) y)
  price_inv_jac_embed [Zoom] (b) {y : KV 4} : Price 0 (ksp y) → Low 0 (y 3) →
    Price 0 (Jac (embed b) y)⁻¹
  jac_embed_shift [Zoom] (b) (y : KV 4) (t : K) :
    Jac (embed b) (AxK.shiftT t y) = Jac (embed b) y

  lifts_factor [Zoom] : Lifts factor
  lifts_unit [Zoom] : Lifts unit
  lifts_embed [Zoom] (b) : Lifts (embed b)
  lifts_jac_embed [Zoom] (b) : Lifts (Jac (embed b))
  lifts_coords [Zoom] (b) : LiftsOn (coords b) {x | x 3 ≠ 0}

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris
