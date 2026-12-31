module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Stone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Wall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Zoom

/-!
# A Yang-Mills workspace through one encounter

Reflecting proof (ADS chapter G). The two legs in `Cell` live in
core coordinates. They also enter a common wall patch for Yang-Mills
calculations, after delaying the minus leg. Here are the patch and
its coordinates, and data for the Yang-Mills field there before waves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Pr Screen
open scoped Matrix

variable [Request] [Design] [Block] [Loom] [Dress] [Beacon] [Lens] [Shade]

class Capsule where
  lam : K
  yaw : K
  conn : Dial → KV 4 → Paint K
  ink : Dial → KV 4 → Sq 5 K
  stress : Dial → KV 4 → Sq 4 K

namespace Capsule

variable [Capsule]

def drum : Drum K where
  rate := (1 + Dress.speed.d0) / lam
  spin := -(Dress.speed.Ω 2 + yaw) / lam

def branch (σ : Bool) : K :=
  bif σ then 0 else K.pi

def t (x : KV 4) : K := x 0 / lam

/-- Direction in core coordinates. -/
def aim (x : KV 4) : KS2 :=
  rayUnit (AxK.rot (-yaw * t x) x)

def offset (x : KV 4) : K := (t x - Lens.cut (aim x)) / Pulse.pitch

/-- From capsule to core. -/
def disk (σ : Bool) (x : KV 4) : KV 4 :=
  ktx (t x - branch σ) ((Pulse.rho (AxK.srad x) / 2) • (aim x).1)

/-- Into capsule coordinates. -/
def enter (σ : Bool) (x : KV 4) : KV 4 :=
  let u := x 0 + branch σ
  AxK.rot (yaw * u) (ktx (lam * u) (chi x • AxK.sdir x))

/-- Core tensor in capsule coordinates. -/
def wrap (σ : Bool) (h : KV 4 → Sq 4 K) (x : KV 4) : Sq 4 K :=
  let J := Cal.Jac (disk σ) x
  Jᵀ * h (disk σ x) * J

/-- Capsule cylinder. -/
def yard : Set (KV 4) :=
  {x | High (c 174) (x 0 - lam * (K.pi / 2)) ∧ High (c 174) (z x)}

/-- Smaller capsule, the part needed for full compatibility. -/
def badge : Set (KV 4) :=
  {x | Price 0 (offset x) ∧ High (s 860) (z x)}

/-- Wide angular motions in capsule coordinates. -/
def cells (p : ℝ) (x : KV 4) : Set (KV 4) :=
  yard ∩ disc p x

/-- Slow field through the capsule. -/
structure Satin {A B : Type} [Reps A B] [Prices A] [Arcs A] (f : Dial → KV 4 → A) : Prop where
  lifts {ξ} (hξ : Vol ξ) : LiftsOn (f ξ) yard
  hol {ξ} (hξ : Vol ξ) {p} (hp : DialTier p ξ) {x} (hx : x ∈ yard) :
    Hol (f ξ) (cells p x)
  price {ξ} (hξ : Vol ξ) {x} (hx : x ∈ yard) : Price 0 (f ξ x)
  twist {ξ ξ' φ} (hξ : Vol ξ) (hξ' : Vol ξ') (hφ : Twist φ ξ ξ') :
    yard.EqOn (f ξ') (f ξ)
  arc {ξ} (hξ : FullLine ξ) {x} (hx : x ∈ yard) : Arc (fun t => f (ξ t) x)

end Capsule

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch
