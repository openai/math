module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Touch
public import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# Penrose patches and clock

Interface for the grazing geometry of F §D1–2, used on ADS annuli.
A `Lamp` carries the common clock and an instance of the dilation parameter.
A `Glass` carries one Penrose chart. See `FrameTheory` for the provider.

## Conventions

* Pocket coordinates are (T,Z,x,y), with x depth increasing to the active side,
  y an angle in pocket units. See `Ann`, `Regular`, `Touch`.
* Penrose coordinates are (U,Z,X,s); X points toward increasing depth;
  the central future direction goes toward increasing y.
* Dilation D=τ^5; pitch h=τ^2. The Penrose chart is defined using a
  `Touch.Chart` (called TC); frequency in TC coordinates corresponds directly
  to the one used in determinant tests.
* ∂U corresponds to `τ^15 ∂T` in TC; ∂Z to `τ^10(∂Z - h∂T)`. In particular
  axial differentiation in TC is `τ^(-13)(∂U + τ^3 ∂Z)`.
* Clock χ in turns (taken modulo one), on the cover. We specify the positive-heading
  patch at any given center in one fundamental angular strip; patch choices need
  not respect reversals or deck symmetries. Clock itself does.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide
open scoped Matrix

/-! ## Clock -/

section
variable [Zoom]

/-- Shared dilation `τ`, frequency `M` and unmultiplied clock `C`. -/
structure Lamp where
  τ : K
  M : K
  C : KV 4 → K

namespace Lamp

variable (l : Lamp)

set_option linter.dupNamespace false in -- dilation D in F (not the chapter namespace)
def D : K := l.τ ^ 5
def h : K := l.τ ^ 2
def k : K := K.sqrt (1 - l.h ^ 2)

/-- Clock frequency scale on a patch. -/
def L : K := l.M * l.τ ^ 12

def χ (p : KV 4) : K := l.M * l.C p

/-- d is the price of D, w a much smaller width charge on geometry. -/
structure Rates (w d : ℝ) (τ M : K) : Prop where
  nonneg : 0 ≤ w
  small : 10^8 * w < d
  pos : 0 < τ
  price : ExactPrice (d/5) τ
  freq : 0 < M
  high : Price (-d/100) (M * τ^12)
  low : Low 0 (M * τ^12)

/-- Triangular orthonormal frame at a pocket point (in pocket units). -/
structure Triad (g F : KMat 4 4) : Prop where
  gram : Fᵀ * g * F = keta 4
  axial : F 0 1 = 0
  fiber₀ : F 2 0 = 0 ∧ F 3 0 = 0
  fiber₁ : F 2 1 = 0 ∧ F 3 1 = 0
  tangent : F 2 3 = 0
  positive : ∀ i, 0 < F i i

/-- Properties on the ring. -/
structure Clear (b : Ann K) (w d : ℝ) : Prop extends Rates w d l.τ l.M where
  slide_eq (p : KV 4) (t z) : l.C (slide t z p) = l.C p + t
  odd (p : KV 4) : l.C (flip p) = -l.C p
  period (p : KV 4) {a : K} : Turn a →
    IntK (l.χ (p + Pi.single 3 (b.a * a)) - l.χ p)
  lifts : Lifts l.C
  hol (p) : Hol l.C (disc (100*w) p)
  shift {p : KV 4} : High (100*w) (p 2) → ∀ q ∈ disc (100*w) p, High 0 (l.C q - l.C p)

  /-- Calibrated slope in the moving triangular frame. -/
  slope {p : KV 4} {r : ℝ} : High (100*w) (p 2) → Price r (p 2) →
    ∀ {F}, Triad (b.gPocket p) F → ∀ {v : KV 4}, Price 0 v →
      Price (min (r - 10*w) (2.35*d))
        (difZ l.C p (F *ᵥ v) - F 0 0 * (v 0 - v 3/l.k))

end Lamp

/-! ## Penrose geometry -/

/-- One Penrose patch.
* `y` pocket-coordinate y of the center (eye),
* `tc` the TC chart at center,
* `port` maps Penrose to pocket coordinates,
* `back` inverse,
* `β`, `κ` coefficients in the angle and depth expansions.
-/
structure Glass where
  y : K
  tc : Touch.Chart
  port : KV 4 → KV 4
  back : KV 4 → KV 4
  β : K
  κ : K

namespace Glass

def eyes (b : Ann K) : Set K :=
  {y | b.Pocket (y/b.a) ∧ |y/b.a| ≤ 100}

def center (y : K) : KV 4 := ![0, 0, 0, y]

/-- Patch domain: X and s of price 0, fibers unrestricted. -/
def patch : Set (KV 4) := {q | Price 0 (q 2) ∧ Price 0 (q 3)}

def window (d : ℝ) (y : K) : Set (KV 4) :=
  {p | Price (2*d) (p 2) ∧ Price d (p 3 - y)}

variable (g : Glass)

def α : K := g.tc.frame 2 2

-- fiber coefficients (TC translations in pocket coordinates)

def A : K := g.tc.frame 0 0
def B : K := g.tc.frame 1 0
def C : K := g.tc.frame 1 1

/-- Unit length of geometry on patch. -/
def unit (b : Ann K) (l : Lamp) : K := g.tc.scale b * l.D^2

/-- Metric on patch, using its unit. -/
def metric (b : Ann K) (l : Lamp) (q : KV 4) : KMat 4 4 :=
  ((g.tc.ratio * l.D^2)^2)⁻¹ • T.Glide.pull b.gPocket g.port q

/-- Flat model in Penrose coordinates. -/
def plane {R : Type} [Zero R] [One R] [Neg R] : Matrix (Fin 4) (Fin 4) R :=
  !![ 0, 0, 0, -1;
      0, 1, 0, 0;
      0, 0, 1, 0;
     -1, 0, 0, 0]

/-- Pocket-coordinate increments for translating by (u,z,0,0). -/
def stepT (l : Lamp) (u z : K) : K := g.A * (l.τ^15 * u - l.τ^12 * z)
def stepZ (l : Lamp) (u z : K) : K :=
  g.B * (l.τ^15 * u - l.τ^12 * z) + g.C * l.τ^10 * z

/-- Geometric estimates on the patch. Includes slip estimate,
valid along entire fibers (by exact affine behavior). -/
structure Lit (b : Ann K) (w d : ℝ) (l : Lamp) : Prop where
  eye : g.y ∈ eyes b
  fair : Touch.Fair b w (center g.y) g.tc
  origin : g.port 0 = center g.y
  slide_eq (q u z) :
    g.port (slide u z q) = slide (g.stepT l u z) (g.stepZ l u z) (g.port q)

  hol : Hol g.port patch
  into : Set.MapsTo g.port patch (window d g.y)
  left : Set.LeftInvOn g.back g.port patch
  hol_back : Hol g.back (window d g.y)
  into_back : Set.MapsTo g.back (window d g.y) patch
  right : Set.LeftInvOn g.port g.back (window d g.y)
  band : window d g.y ⊆ b.pocketBand
  det {q} : q ∈ patch → (T.Glide.jac g.port q).det ≠ 0

  wide : Hol g.port (disc (-0.8*d) 0)
  wide_val {q} : q ∈ disc (-0.8*d) 0 → Price (0.19*d) (g.port q - center g.y)

  β_bound : |g.β - 1| ≤ 0.02
  κ_bound : |g.κ - 1/2| ≤ 0.04
  drift {q} : Price 0 q → Price (0.9*d) (g.port q - center g.y)
  depth {q} : q ∈ patch →
    Price (0.9*d) (g.port q 2 / l.D^2 - (g.α * q 2 - g.κ * q 3^2))
  angle {q} : q ∈ patch →
    Price (0.9*d) ((g.port q 3 - g.y)/l.D - g.β * q 3)

  across {q F} : q ∈ patch → Lamp.Triad (b.gPocket (g.port q)) F →
    Price (0.9*d) (g.tc.frame - g.tc.ratio • F)
  column₀ {q} : q ∈ patch →
    (T.Glide.jac g.port q).col 0 = l.D^3 • g.tc.frame.col 0
  column₁ {q} : q ∈ patch →
    (T.Glide.jac g.port q).col 1 = l.D^2 • (g.tc.frame *ᵥ ![-l.h, 1, 0, 0])
  column₂ {q} : q ∈ patch →
    Price (0.9*d) ((l.D^2)⁻¹ • (T.Glide.jac g.port q).col 2 - g.tc.frame.col 2)
  column₃ {q} : q ∈ patch →
    Price (0.9*d) (l.D⁻¹ • (T.Glide.jac g.port q).col 3 - g.tc.frame *ᵥ ![1,-l.h,0,l.k])

  /-- Converting a bounded velocity from triangular-frame components. -/
  velocity {q F} {v : KV 4} : q ∈ patch → Lamp.Triad (b.gPocket (g.port q)) F →
    Price 0 v →
    let z := (T.Glide.jac g.port q)⁻¹ *ᵥ (F *ᵥ v)
    Price (0.9*d)
      (g.tc.ratio • ![l.D^3 * z 0, l.D^2 * z 1, l.D^2 * z 2, l.D * z 3] -
       ![v 0 + l.h * v 1 - l.k * v 3, v 1 + l.h * v 3 / l.k, v 2, v 3 / l.k])

  hol_metric : Hol (g.metric b l) patch
  slide_metric {q} : q ∈ patch → ∀ u z,
    g.metric b l (slide u z q) = g.metric b l q
  flat {q} : q ∈ patch → Price (0.79*d) (g.metric b l q - plane)

  hol_clock : Hol (l.χ ∘ g.port) patch
  slip {q} : q ∈ patch →
    Price (0.3*d) ((l.χ (g.port q) - l.χ (center g.y))/l.L - g.A * (l.τ^3 * q 0 - q 1))

end Glass
end

/-! ## Formal coefficients -/

namespace Glass

abbrev XS (R : Type) [CommSemiring R] := MvPolynomial (Fin 2) R
abbrev Recipe := MvPolynomial Touch.GermVar ℝ

/-- A dilation series template in τ. -/
structure Pattern where
  term : ℕ → Matrix (Fin 4) (Fin 4) (XS Recipe)
  flat : term 0 = plane
  degree (n i j) : (term n i j).totalDegree ≤ 100*n

variable [Zoom]

def Pattern.specialize (P : Pattern) (g : Touch.GermVar → K) (n : ℕ) (i j : Fin 4) :
    XS K :=
  MvPolynomial.map (MvPolynomial.aeval g).toRingHom (P.term n i j)

def xs (q : KV 4) : Fin 2 → K := ![q 2, q 3]

structure Fits (w d : ℝ) (l : Lamp) (P : Pattern) (g : Touch.GermVar → K)
    (metric : KV 4 → KMat 4 4) : Prop where
  coeff (n : ℕ) (i j v) : Price (-10000 * (n:ℝ) * w) ((P.specialize g n i j).coeff v)
  error (n : ℕ) {q} : q ∈ patch → ∀ i j,
    Price ((n:ℝ) * (d/5 - 10000*w)) (metric q i j -
      ∑ k ∈ Finset.range n, l.τ^k * MvPolynomial.eval (xs q) (P.specialize g k i j))

end Glass

/-! ## Families -/

namespace Glass

variable [Zoom]

structure Readable (b : Ann K) (w : ℝ) (lam : K) (c : KV 4 → Touch.Chart) : Prop where
  frame : LiftsOn (fun y => (c (center y)).frame) (eyes b)
  germ (i) : LiftsOn (fun y => (c (center y)).germ b lam i) (eyes b)
  price_germ : ∀ y ∈ eyes b, ∀ (n : ℕ) v i j,
    Price (-100 * (n+1:ℝ) * w) ((c (center y)).germ b lam (some (⟨n,v⟩,i,j)))

structure ArrayOK (b : Ann K) (w d : ℝ) (lam : K) (c : KV 4 → Touch.Chart)
    (l : Lamp) (p p' : Pattern) (g : K → Glass) : Prop where
  at_eye : ∀ y ∈ eyes b, (g y).y = y
  tc : ∀ y ∈ eyes b, (g y).tc = c (center y)
  lit : ∀ y ∈ eyes b, (g y).Lit b w d l
  fits : ∀ y ∈ eyes b,
    Fits w d l p ((g y).tc.germ b lam) ((g y).metric b l)
  cofits : ∀ y ∈ eyes b,
    Fits w d l p' ((g y).tc.germ b lam) (fun q => ((g y).metric b l q)⁻¹)
  β : LiftsOn (fun y => (g y).β) (eyes b)
  κ : LiftsOn (fun y => (g y).κ) (eyes b)
  port : LiftsOn (fun a => (g a.1).port a.2) (eyes b ×ˢ patch)
  back : LiftsOn (fun a => (g a.1).back a.2)
    {a : K × KV 4 | a.1 ∈ eyes b ∧ a.2 ∈ window d a.1}

end Glass

/-- Penrose charts and clock. All needed dilation expansion coefficients
are given by universal templates (`pattern` for metric and `copattern`
for inverse metric), using only the data at the centers.

`read` is available before choosing a dilation.
`furnish` gives the lamp and corresponding glasses, working at
all patch centers with a single family (in particular, we provide joint
lifts). The glasses in `furnish` use the same TC charts as in `read`;
thus tests using the templates concern exactly those data.
-/
class FrameTheory where
  pattern : Glass.Pattern
  copattern : Glass.Pattern
  read [Zoom] {tests b w lam mz c} :
    Ann.Regular b w → Touch.Family tests b lam mz w c → Glass.Readable b w lam c
  furnish [Zoom] {tests b w d lam mz c τ M} :
    Ann.Regular b w → Touch.Family tests b lam mz w c → Lamp.Rates w d τ M →
      ∃ l : Lamp, l.τ = τ ∧ l.M = M ∧ l.Clear b w d ∧
        ∃ g, Glass.ArrayOK b w d lam c l pattern copattern g

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place
