module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Aurora.Weather.Ice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Campaign.Earlier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.KPulse

/-!
# Weather law

We formulate Doppler tests for the earlier wing moves with respect to either
a pulse harmonic or a harder frequency sheet. These are for the carrier test
of the pulse transmission theorem: detect high frequency by the phase rate
of change along the slope variable of the earlier ruling.

Here we contract for these tests **uniformly for fresh amplitudes**, and
likewise contract for the meridian components and pure pulse inverse. The
application to particular coated fields or to closure of grammars is
separate.

See ADS dann (transmission and the deals for earlier layers).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace Aurora.Weather

open ZoomCalc T.Glide Place
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

open DSL Campaign D.Geo DSL.Geo

/-- Family of earlier rulings. -/
abbrev Reel := Palette Unit (Fin 3)

/-- Hypotheses for testing: an earlier skein, with coefficients usable
through broad spatial poses. -/
structure Gust (b : Book) (e : Reel) : Prop where
  shape : ∃ t, Earlier b.ann b.yr t ∧
    ∀ v, ∃ w, t.Holds w ∧ e.rule () v = Silo.Tabs.ruling w
  band : e.band < hush b
  weather : ∃ q η cost W P,
    e.Quality q η cost ∧ BasisSet P ∧ e.Installed W P ∧
    ∀ c, P c → ∀ X, PoseLegit b.yr X → Price (2*b.d) (X 0 2) →
      ∀ v : K → KV 3, Arc (fun t => c () (v t, b.ann.pocketChart (X t)))

variable (e : Reel)

/-- Prices and geometry for pulse transmission. -/
structure Pace (r s : ℝ) : Prop where
  gap : r + e.band < s
  cheap (v l) : Pulse.Cheap r e () v l

/-- Cartesian point as a function of slope. -/
def stop (v : KV 3) (l : Launch K) (w : K) : KV 4 :=
  (e.chart () v).pos ((e.warp () v).unbend (l, w))

/-- Beat tests. -/
def Tests (r s : ℝ) (p : KV 3 → KV 4 → K) (Y : KV 4 → KC) : Prop :=
  ∀ v l w n, flare n (Pulse.light e () v l w) ≠ 0 →
    let u := p v (stop e v l w)
    Pulse.Beat r s u (fun δ => KC.wave (-(u * δ)) * Y (stop e v l (w + δ)))

/-- Dyadic probes. -/
def probe (n : ℕ) (ζ : K → KC) (m : K) (v : KV 3) (X : KV 4) (u : K) : KC :=
  flare n ((e.chart () v).pad X) * ζ (u / m)

variable {b : Book} (a : Atlas b)

/-- Tests against fresh amplitudes at a pulse harmonic. -/
structure TestsPure (η : K) (r s : ℝ) (p : KV 3 → KV 4 → K) : Prop
    extends Pace e r s where
  lifts : Lifts (Function.uncurry p)
  probe (n ζ m) : UniformZ e.band ζ →
    (∀ x, ζ x ≠ 0 → x ∈ Set.Icc (1 / 2) 2) → m ≠ 0 →
    Still b (fun v X => probe e n ζ m v X (p v X))
  tests (Y) : Fresh a η Y → Tests e r s p Y

/-- Tests against fresh amplitudes at hard frequencies. -/
structure TestsEH {I R : Type} [Reps I R] (g : Lightbox b I)
    (r s : ℝ) (p : KV 3 → KV 4 → I → K) : Prop extends Pace e r s where
  lifts : LiftsOn
    (fun z : KV 3 × KV 4 × I => p z.1 z.2.1 z.2.2)
    {z | z.2.2 ∈ g.grid}
  probe (n ζ m) : UniformZ e.band ζ →
    (∀ x, ζ x ≠ 0 → x ∈ Set.Icc (1 / 2) 2) → m ≠ 0 →
    Hush a g (fun v X i => probe e n ζ m v X (p v X i))
  tests (i Y) : FreshEH g i Y → Tests e r s (fun v X => p v X i) Y

/-- All aperture claims. -/
structure Law : Prop where
  axesOK (p) : p ∈ b.ann.pocketBand →
    (axes b p).det ≠ 0 ∧ Price (-0.001*b.d) (axes b p) ∧ Price (-0.001*b.d) (axes b p)⁻¹
  west (g : Glass) (q) : g.Lit b.ann b.w b.d a.lamp → q ∈ Glass.patch →
    ∃ α : K, ExactPrice b.d α ∧ ∀ v : KV 4, Price (-0.5*b.d) v → v 3 = 1 →
      ∃ z, Price (0.3*b.d) (z - Pi.single 0 1) ∧
        α⁻¹ • (T.Glide.jac (b.ann.pocketChart ∘ g.port) q *ᵥ v) = axes b (g.port q) *ᵥ z
  axes (p t z) : b.Shutter p →
    let f := Rotate.Iso.az t z
    ∃ q, b.Shutter q ∧ b.ann.pocketChart q = f.pos (b.ann.pocketChart p) ∧
      axes b q = f.m * axes b p
  ice [Size] : ∃ d, Ice a d
  compass : Compass a
  tempo {I R : Type} [Reps I R] (m : Lightbox b I) : Exposure a m → ∃ per, Tempo a m per
  testsPure (e : Reel) (η) : Gust b e → Snow b η → ∃ r s p, TestsPure e a η r s p
  testsEH (e : Reel) {I R : Type} [Reps I R] (m : Lightbox b I) :
    Gust b e → Exposure a m → ∃ r s p, TestsEH e a m r s p

end Aurora.Weather
end

open ZoomCalc Aurora.Weather Place

class AuroraWeatherTheory [Request] [Design] [Forecast] : Prop where
  law : ∀ [Zoom] {b} {a : Atlas b}, Dawn a → Law a

namespace Aurora.Weather.Dawn
export AuroraWeatherTheory (law)
end Aurora.Weather.Dawn

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
