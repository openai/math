module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Palette
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.BridgeBell
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Ear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.KinMsg
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Optic

/-!
# Profile class for matching

For ADS qscreen. The full class
`Range.Full` is designed to be preserved by the corrections in
the matching problem. On the outside, after cutting out a suitable
inner ball, we use the palette calculus. In the center (`Mantle`)
we have the two-ended expansion in radial variables

* X = ρ / b,
* Y = m T / ρ.

Here ρ is twice the stereographic radius, b is a local scale
adapted to the strip width L, m is the small body scale `ftn`,
and T is ≥1 (the basic case uses 1). Thus as X and Y become small
we are in a corner region where the terms X^i Y^j with log
coefficients correspond to in rescaled coordinates.
No truncations in either variable are needed in this calculus.

We also consider profiles for m = 0. They live on the punctured
disk and have an expansion in positive powers and Tate logs of X
(the **outer face**; see `Front`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab Echo
open scoped Matrix

variable [Request] [Design] [Block] [Loom]

/-- Profile parameters: cost ceiling k, palette plan P (before
heating), axes Q, compact-part width w and buffer T. -/
structure Range where
  k : ℝ
  P : Plan
  Q : KMat 3 3
  w : ℝ
  T : K

/-- Radial variable for matching. -/
def rhoDisk (x : KV 4) : K := 2 * krad (space x)

namespace Hear

/-- Allowed heat parameters for matching. -/
def Heat (j : ℝ) : Prop := 12 ≤ j ∧ j ≤ 15

def hot (P : Plan) (j : ℝ) : Plan := { P with heat := some j }

/-- Allowed small body scales here. -/
def Mass (m : K) : Prop := m = ftn ∨ m = 0

/-- Spatial shell: ρ positive and at least 3m, through the wall. -/
def fieldSet (m : K) : Set (KV 4) :=
  {x | 0 < rhoDisk x ∧ 3 * m ≤ rhoDisk x ∧ x ∈ kTube}

/-- Small radial scale for angular resolution and cutoffs. -/
def b (s : Strip) (j : ℝ) (t : K) : K := mon j * s.L t

def xRat (s : Strip) (j : ℝ) (x : KV 4) : K := rhoDisk x / b s j (x 0)

def yRat (m T : K) (x : KV 4) : K := m * T / rhoDisk x

def mask (s : Strip) (j : ℝ) (x : KV 4) : K := K.smoothTransition (2 * xRat s j x - 1)

def crop {A : Type} [SMul K A] (s : Strip) (j : ℝ) (u : TField A) : TField A :=
  fun θ x => mask s j x • u θ x

def timeDisc (P : Plan) (t : K) : Set K := {t' | High P.p ((t' - t) / P.s.L t)}

def earDisc (r : ℝ) (x : KV 4) : Set (KV 3) :=
  {z | High r ((rhoDisk x)⁻¹ • (z - space x))}

def gapScale (s : Strip) (m T : K) (j : ℝ) (t : K) : K := m * T / b s j t

/-- The profile as a function of X on a fixed radial line. -/
def ray {A : Type} (s : Strip) (j : ℝ) (u : TField A) (θ : Phase) (t : K)
    (n : KS2) (ξ : K) : A :=
  u θ (ktx t ((b s j t * ξ / 2) • n.1))

end Hear

open Hear

namespace Range

variable (R : Range)

structure Valid (j : ℝ) : Prop where
  plan : R.P.Valid R.k
  cold : R.P.heat = none
  ceiling : R.k ≤ (s 488 : ℝ)
  axes : R.Qᵀ * R.Q = 1 ∧ R.Q.det = 1
  upright : Price 20 (R.Q - 1)
  width_lo : (c 130 : ℝ) ≤ R.w
  width_hi : R.w ≤ (c 130 : ℝ) * haze
  buffer : 1 ≤ R.T
  buffer_price : Price (-(s 488 : ℝ)) R.T
  heat : Heat j

/-- Exterior region with an annular halo at the screen. -/
def pastScreen (m : K) : Set (KV 4) :=
  {x | 0 < rhoDisk x ∧
       (3 * m ≤ rhoDisk x ∨ High R.w ((rhoDisk x - 3 * m) / rhoDisk x))}

/-- Full domain with halos. -/
def thru (m : K) : Set (KV 4) :=
  R.pastScreen m ∩ kThick (2 * R.k) kTube

/-- The part using the centered description. -/
def spot (m : K) (j : ℝ) : Set (KV 4) :=
  {x ∈ R.pastScreen m | Price 0 (xRat R.P.s j x)}

/-- Widths for the knob variables on the screen. The input is
a function of inner time (lab time divided by ftn). -/
structure Knows (v : ℝ) (a : K → Knob) : Prop where
  bell (n) : Bell R.P v (fun t => Knob.point n (a (t / ftn)))
  lifts : Lifts (fun p : K × KS2 => Knob.point p.2 (a p.1))
  hol (t n) : Hol (a t).1 (kBall R.w n)
  yaw (t) (n : KS2) :
    Hol (fun φ => (a t).1 (KSph.toSph (ksp (AxK.rot φ (ktx 0 n.1))))) (disc R.P.p 0)

variable {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A]
  [Cart A] [Reps A B]

/-- Centered profile on the spot, including the annular halo.

Time width is the strip width times d^p. On the body scale we allow
spatial width to be more costly (but retain angular d^p width in the
yaw around the oblique axis). Away from it the spatial width in
annular units is d^p. In particular on the outer face we always
have this width.
-/
structure Mantle (m : K) (j v : ℝ) (u : TField A) : Prop where
  neutral (x) : x ∈ R.spot m j → ∀ θ, u θ x = u 0 x
  price (x) : x ∈ R.spot m j → Price v (u 0 x)
  lifts : LiftsOn (u 0) (R.spot m j)
  period (t y) : ktx t y ∈ R.spot m j →
    ∀ z : K, IntK z → u 0 (ktx (t + K.pi * z) y) = u 0 (ktx t y)
  time (x) : x ∈ R.spot m j →
    Hol (fun t => u 0 (ktx t (space x))) (timeDisc R.P (x 0))
  annulus (x) : x ∈ R.spot m j →
    Hol (fun y => u 0 (ktx (x 0) y)) (earDisc R.w x)
  wide (x) : x ∈ R.spot m j → High 0 (yRat m R.T x) →
    Hol (fun y => u 0 (ktx (x 0) y)) (earDisc R.P.p x)
  yaw (x) : x ∈ R.spot m j →
    Hol (fun φ => u 0 (ktx (x 0) ((R.Q * turntable φ * R.Qᵀ) *ᵥ space x))) (disc R.P.p 0)
  neck (t n) :
    Neck.Both (gapScale R.P.s m R.T j t) (ray R.P.s j u 0 t n)

/-- Profile on the spatial shell, with centered and exterior
descriptions. These overlap since X ≳1 still lies in `spot` as
long as X has price 0. -/
structure FieldOK (m : K) (j v : ℝ) (u : TField A) : Prop where
  mantle : R.Mantle m j v u
  bulk : (hot R.P j).Bulk R.k (crop R.P.s j u)
  deck : DeckT u (fieldSet m)
  price (θ x) : x ∈ fieldSet m → Price v (u θ x)

/-- Matched profile on the small-body domain. -/
abbrev Full (j v : ℝ) (u : TField A) : Prop := R.FieldOK ftn j v u

/-- Outer-face profile on the punctured domain. -/
abbrev Front (j v : ℝ) (u : TField A) : Prop := R.FieldOK 0 j v u

end Range

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
