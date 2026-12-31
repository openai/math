module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.ChirpPair.KPair

/-!
# Motion estimates for chirp payments

An analytic binder for the gliding annulus argument (ADS dann, using the
chirp interaction mechanism of bchirp; compare also F C.1–4 on movers).
See also `K.Pair` and `K.Cloud`. Here payments are allowed even when
the marker programs are not at accessible positions, with **no**
multiplicity restriction. The target calculus is defined directly by
widths (motion tests), including widths that are broader in one part of a
ruling than in another. Stability under kernels, including **two-point**
kernel operations, is a cancellation statement.

Geometry vocabulary: use an affine straightener between slope lines. This
accounts for motion of both endpoints of a chord. Take the relative depth
at a slope value to have price d (e.g., using the nearer endpoint, clipping
depth below some scale). A natural width is proportional to the square root
of depth; there may also be an extra fee (`slack`). Thus:

* `Route`: how to move launch variables; straightener; depth; a fee T.
* `Fleet`: a set of tests. There is also a compulsory (can be very narrow)
  global width test.
* Real point motion: on a route, residual from straightened slope has high
  price slack + T + d/2.
* `Weather`: one-point profiles with the corresponding Arc widths.
* `Signal`: tests for profiles to be used in the **dummy** position. On
  routes with T large (narrow motion) the test simplifies; otherwise we
  again use depth.
* `Fleet.Armed` specifies geometry, kernel constraints, and that `q.Ret`
  is precisely `Weather`.
* `Charge` supplies `q.Works` and a real-motion Arc property of the pair
  profiles (including at nonzero charge), for sufficiently narrow tests.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
section
namespace Flight
open Classical ChirpPair ZoomCalc

variable [Zoom]

/-- A route for moving the launch label and slope.
The straightener maps anchor slope `z` to `alpha * z + off`. -/
structure Route (X : Type) where
  T : ℝ
  /-- How small a perturbation the motion test allows (enables
  differentiation). May be chosen arbitrarily narrow, per route. -/
  eta : ℝ
  path : K → X
  alpha : K → K
  off : K → K
  zone : Set K
  depth : K → ℝ

structure Fleet (β X : Type) where
  /-- Fee, at least kernel bandwidth. -/
  slack : ℝ
  /-- Price of the near-diagonal gap in the binder proof. -/
  b : ℝ
  /-- Vertical fee (dummy point width in `Works`). -/
  W : ℝ
  /-- Global fee for slope. -/
  mist : ℝ
  /-- Global fee for launch. -/
  frost : ℝ
  routes : β → Set (Route X)

variable {σ β X R : Type}

namespace Route

/-- Straightener. -/
def land (r : Route X) (t y : K) : K := r.alpha t * y + r.off t

/-- Price from a square-root depth. The full fee adds slack. -/
def toll (r : Route X) (w : K) : ℝ := r.T + r.depth w / 2

/-- Test paths can also reparametrize (by `τ`). -/
structure Launch [AddCommGroup X] [Prices X] [Arcs X]
    (r : Route X) (τ : K → K) (x : K → X) : Prop where
  arcTime : Arc τ
  time : Set.MapsTo τ delta delta
  arc : Arc x
  near : ∀ t ∈ delta, High r.eta (x t - r.path (τ t))

end Route

namespace Fleet

variable (F : Fleet β X)

/-- Minus price of the phase multiplier `B`. -/
def chirp : ℝ := 2 * F.b + F.slack

/-- Glacial routes account for the global rectangle
`disc frost` (launch) × `disc mist` (slope). -/
def glacial (x : X) : Route X where
  T := F.mist - F.slack
  eta := F.frost
  path := fun _ => x
  alpha := fun _ => 1
  off := fun _ => 0
  zone := Set.univ
  depth := fun _ => 0

def tests (i : β) : Set (Route X) :=
  F.routes i ∪ Set.range F.glacial

/-- Test in the dummy variable. When `2*T ≤ b` require motions
accounting for depth; otherwise all motions of fee slack + T.
Very remote positions don't use straightening. -/
def dummy (r : Route X) (τ : K → K) (u : K) (v : K → K) : Prop :=
  if 2 * r.T ≤ F.b then
    ∀ t ∈ delta, High (F.slack + r.toll u) (v t - (if Price 0 u then r.land (τ t) u else u))
  else ∀ t ∈ delta, High (F.slack + r.T) (v t - u)

variable [AddCommGroup X] [Prices X] [Arcs X] [Reps X R]

/-- Test in the real variable. -/
structure Ride (r : Route X) (τ : K → K) (x : K → X) (u : K) (w : K → K) : Prop where
  launch : r.Launch τ x
  zone : u ∈ r.zone
  arc : Arc w
  width : ∀ t ∈ delta, High (F.slack + r.toll u) (w t - r.land (τ t) u)

/-- One-point width criterion. -/
structure Weather (f : FieldOn β (OnePt X)) : Prop where
  lifts (i) : Lifts (f i)
  air {i r τ x u w} : r ∈ F.tests i → F.Ride r τ x u w →
    Arc (fun t => f i (x t, w t))

/-- Width criterion for programs. -/
structure Signal (f : FieldOn β (OnePt X)) : Prop where
  lifts (i) : Lifts (f i)
  air {i r τ x u v} : r ∈ F.tests i → r.Launch τ x → Arc v →
    F.dummy r τ u v → Arc (fun t => f i (x t, v t))
  vertical (i x u) : Price 0 u → Hol (fun v => f i (x, v)) (disc F.W u)

/-- Geometry for each non-compulsory route. -/
structure Track (r : Route X) : Prop where
  fee : 0 ≤ r.T
  depth (y) : r.depth y ∈ Set.Icc 0 (2 * r.T)
  lip {y z} : r.depth y < r.depth z → Low (r.depth y) (y - z)
  zone {u} : u ∈ r.zone → Price 0 u
  alpha : Arc r.alpha
  off : Arc r.off
  slope : ∀ t ∈ delta, High (F.slack + r.T) (r.alpha t - 1)
  shift : ∀ t ∈ delta, High (F.slack + r.T) (r.off t)

variable (q : ChirpPair.Request σ β X)

/-- Slope hypotheses. -/
structure Warp : Prop where
  g (i) : Lifts (q.g i)
  leg (i) : Lifts (q.L i)
  ray (i x) : UniformZ F.slack (q.ray i x)
  legendre (i x y) : HasDifZ (fun w => q.L i (x, w)) y 1 (q.ray i x y)
  sec (i x y z) : y ≠ z →
    ExactPrice 0 ((q.ray i x y - q.ray i x z) / (y - z))
  price (i x y) : Price 0 y → Price (F.chirp - F.W) (q.ray i x y)
  lip (i x y z) {p} : 0 ≤ p → High p (y - z) →
    High p (q.g' i (x, y) - q.g' i (x, z))
  arc {i r τ x} : r ∈ F.tests i → r.Launch τ x → ∀ y,
    Arc (fun t => q.g i (x t, y)) ∧ Arc (fun t => q.L i (x t, y))
  motion {i r τ x} : r ∈ F.tests i → r.Launch τ x → ∀ y, ∀ t ∈ delta,
    High (F.slack + r.T) (q.g i (x t, y) - q.g i (x 0, y)) ∧
    High (F.slack + r.T) (q.g' i (x t, y) - q.g' i (x 0, y))

/-- Setup for the binder. Propagation: for an allowed parent,
a guarded child must be allowed too and its depth agrees in price
with the max of the parent depth and the gap (clipped above). We
require this as an implication to an anchor even when the guard
is observed during the motion. -/
structure Armed : Prop where
  down : MI.Down q.D
  edge : 0 ≤ q.U
  slack : q.U ≤ F.slack
  near : 0 < F.b
  chirp : ExactPrice (-F.chirp) q.B
  width : F.chirp ≤ F.W
  mist : F.chirp ≤ F.mist
  frost : F.mist ≤ F.frost
  track {i r} : r ∈ F.routes i → F.Track r
  ret {a f} : a ∈ q.D → (q.Ret a f ↔ F.Weather f)
  guard {s p} : q.Guard s p → F.Weather p
  support {s p} : q.Guard s p → ∀ i z, p i z ≠ 0 → Price 0 z.2
  child {i r τ x u w s p} : r ∈ F.routes i → F.Ride r τ x u w →
    q.Guard s p → ∀ t ∈ delta, ∀ y g,
      p i (x t, y) ≠ 0 → 0 < s.sign * (y - w t) → ExactPrice g (y - w t) →
      let d := min (r.depth u) (max g 0)
      ∀ u', High (F.slack + (r.T + d/2)) (y - r.land (τ t) u') →
        u' ∈ r.zone ∧ r.depth u' = d
  program {a f} : a ∈ q.D → q.pay → q.Program a f → F.Signal f
  warp : F.Warp q

variable [Module K X]

/-- The closure and averaging statements, suitable also for
running a Cloud. Plus a motion test on pairs, for routes narrow
enough for the chirp. -/
structure Cleared : Prop extends DSL.Alg q.D q.Ret where
  works : q.Works F.W
  edge {a f s χ d p} : a ∈ q.D → q.Ret a f →
    Ann q.U s χ → 0 < d → q.Guard s p →
    q.Ret a (ChirpPair.Request.oneEdge q.g χ d (p * f))
  dif {a f} (u : OnePt X) : a ∈ q.D → q.Ret a f →
    q.Ret a (fun i z => difZ (f i) z u)
  landing {a μ f} : a ∈ q.D → q.Paired a μ f →
    ∀ {i r τ x u w}, r ∈ F.routes i → F.Ride r τ x u w →
      F.W ≤ F.slack + r.T →
      ∀ v, Price 0 v →
        (∀ t ∈ delta, High F.chirp (q.L i (x t, v) - q.L i (x 0, v))) →
        Arc (fun t => f i ((x t, w t), v))

end Fleet
end Flight
end

open ZoomCalc

class Charge : Prop where
  clear :
    ∀ [Zoom] {σ β X R : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X]
      [Cart X] [Reps X R] [AddCommGroup R] [Module ℝ R] [RepsCart X R]
      {q : ChirpPair.Request σ β X} {F : Flight.Fleet β X},
    F.Armed q → F.Cleared q

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G
