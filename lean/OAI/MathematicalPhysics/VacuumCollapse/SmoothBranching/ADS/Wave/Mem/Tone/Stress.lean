module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Dens.Edge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.DensAPI

/-!
# Distant membranes: stress

Reflecting proof, ADS hcell. The stress expansion has two leading
terms. The first arises from the longitudinal modulations and is central
for relatively small rotation rate. The second is the transverse
response, important also for near-vertical inclinations. Both
terms matter in the bridge between the vertical and horizontal charts.

We give the expansion for the actual stress. We distinguish:

* little-oh errors in the two leading terms (also controlled
  to first order under parameter changes);
* power errors on the overall stress scale.

This supports normalizations by small inclination cosine or sine:
one can further exploit exact symmetry of groups of terms or of the deficit;
power savings can then survive appropriate division.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Tone

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra Hart WGeo

variable [Request] [Design] [Book] [Block] [Selection] [Loom] [Limit] [Theory]
  [Through] [Prime] [Stages]

structure Recipe where
  D : K
  d : K
  C : K
  late : Reel → K
  tilt : Reel → K

def Recipe.long (r : Recipe) (p : Reel) : K :=
  (r.D / p.σ^2) / p.k^3 *
    ((p.Λ * p.j^2 + p.w*p.c*p.j)/2 - r.d + r.C*p.s/p.σ + r.late p)

def Recipe.skew (r : Recipe) (p : Reel) : K :=
  p.ell * p.w * (Theory.slope / Hart.mu) / K.sqrt p.Λ * (p.ζ + r.tilt p)

structure Cross (p : Reel) : Prop where
  reach : p.Reach
  zeta : p.ζ ≲ₖ 1

structure Belt (p : Reel) : Prop extends Cross p where
  jk : p.j * p.k ≲ₖ 1
  pos : 0 < p.s
  sine : p.s ≐ₖ 1

structure Pol (p : Reel) : Prop extends Cross p where
  wind : p.w = mon (-1 + a₀/2)
  cos : 0.4 ≤ p.c
  imbal : Price (a₀/5) p.j

structure Grain (r : Recipe) (ell ts : K) : Prop where
  D_pos : 0 < r.D
  D : r.D ≐ₖ 1
  d : r.d ∈ Set.Icc 0.001 100
  C : |r.C| ≤ 1 / 10^40
  eq {p : Reel} : Belt p → p.ell = ell → p.ts = ts →
    p.stress 0/p.σ^2 - p.s^2 * (p.c * r.long p + r.skew p)
      ≲ₖ[thin] mon (500*flare) * (p.ell * |p.k| + 1/|p.k|^3)
  pol {p : Reel} : Pol p → p.ell = ell → p.ts = ts →
    p.stress 0/p.σ^2 - p.s^2 * r.skew p
      ≲ₖ[thin] mon (500*flare) * (p.size^2 * p.ell * p.w)
  late {p : K → Reel} : Reel.Sweep 3 p →
    (∀ t ∈ delta, Belt (p t)) →
    (p 0).ell = ell → (p 0).ts = ts →
    Fog haze 3 1 (fun t => (p t).j * (p t).k) →
    Fog haze 3 1 (fun t => (p t).ζ) →
    Speck (fun t => r.late (p t))
  tilt {p : K → Reel} : Reel.Sweep 3 p →
    (∀ t ∈ delta, Cross (p t)) →
    (p 0).ell = ell → (p 0).ts = ts →
    Fog Budget.base 1 1 (fun t => (p t).ζ) →
    Speck (fun t => r.tilt (p t))

class Stress : Prop where
  arc {p : K → Reel} : Reel.Sweep 3 p → After (fun t => (p t).stress 0)
  recipe (ell ts : K) : ∃ r, Grain r ell ts

/-! ## Principal stresses -/

open Dens

/-- Meridian integral (longitude marginal). -/
def chord (b : K → K → K) : K → K :=
  fun φ => ∫ᶻ y, b y φ

/-- Pure-longitude coefficient and its expansion. -/
structure Sonata (r : Recipe) (ell ts : K) : Prop where
  D_pos : 0 < r.D
  D : r.D ≐ₖ 1
  d : r.d ∈ Set.Icc 0.001 100
  C : |r.C| ≤ 1 / 10^40
  late {p : K → Reel} : Reel.Sweep 3 p →
    (∀ t ∈ delta, Belt (p t)) →
    (p 0).ell = ell → (p 0).ts = ts →
    Fog haze 3 1 (fun t => (p t).j * (p t).k) →
    Fog haze 3 1 (fun t => (p t).ζ) →
    Speck (fun t => r.late (p t))
  beat {p : Reel} : Belt p → p.ell = ell → p.ts = ts →
    let s := p.front 0
    beat (chord (s.paintU 0 0)) (chord (s.paint 0 0)) =
      p.σ^2 * p.s^2 * r.long p

/-- Trace test in the expansion of transverse stress.
Here q is the column of an unmodulated system.
-/
def accent (q : K → K) (u l : K → K → K) : K :=
  ∫ᶻ y, ∫ᶻ φ,
    K.cos φ * u y φ * (2 * ∫ᶻ t in 0..y, q t) +
    2 * K.sin φ * l y φ * q y
    ∂circleZ

structure Still (b : K → K → K) : Prop where
  lifts : Lifts (Function.uncurry b)
  support {y φ} : b y φ ≠ 0 → Price 0 y

structure TuneLine (p : Reel) (b : K → K → K) : Prop extends Still b where
  smooth : SmoothZ (Function.uncurry b) Set.univ
  periodic (y) : PeriodicAngle (b y)
  half (y φ) : b y (φ + K.pi) = b y φ
  value (y φ) : Price 0 (b y φ)
  slope (y φ) : Dens.slope (b y) φ ≲ₖ[thin] p.k⁻¹

structure Picture (p : Reel) (s : Seat) (z : Vars) (q : K → K) : Prop where
  paint : TuneLine p (s.paint 0 0)
  u : TuneLine p (s.paintU 0 0)
  l : TuneLine p (s.paintL 0 0)
  rise (y φ) : s.paintL 0 0 y φ ≲ₖ[thin] p.k⁻¹
  center : Lifts q
  support {y} : q y ≠ 0 → Price 0 y
  even (y) : q (-y) = q y
  value (y φ) : s.paint 0 0 y φ - q y ≲ₖ[thin] |p.j| + |p.k|⁻¹
  traceU : Still (s.traceU 0 z)
  traceL : Still (s.traceL 0 z)
  accent :
    accent q (s.traceU 0 z) (s.traceL 0 z) -
      p.σ^2 * p.ell * p.w * p.s * Hart.Theory.stress p.freq p.z
        ≲ₖ[thin] p.ell * p.w * p.s * (|p.j| + |p.k|⁻¹)

class Poster : Prop where
  picture {p : Reel} : p.Reach →
    let s := p.front 0
    ∃ q, Picture p s (s.resolvent true (-s.tilt)) q
  sonata (ell ts : K) : ∃ r, Sonata r ell ts

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Tone
