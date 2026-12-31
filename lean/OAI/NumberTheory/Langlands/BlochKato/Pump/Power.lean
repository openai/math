module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Spool
public import OAI.NumberTheory.Langlands.BlochKato.Engine.Defs
public import OAI.NumberTheory.Langlands.EN.Geo.Embed
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Pressure payload

`Power` on an engine is the **conclusion** sought from the pressure pump.
It includes:

* lens inequalities for light states (`Lenses`);
* access to arbitrarily precise spools for pressure, embedding in the engine,
  with a release rule from aperture displacements to real eye displacements.

This file is part of the interface for P9 two-ended calibration.
Like the spools themselves, the estimates here are in **replica units**.
The slope of an exceptional ray uses vertical depth `r` per unit horizontal.
Sun depths are constant parameters (`t`). An ordinary short patch
meets a ray with footprint (`rayFactor` times age).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open Analysis.Langlands

open EN Lab _root_.MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {B : Surface G}

/-- Total-angular squared distance sampled at depth t (box-reading normalized by t). -/
def blink {X : Geo finiteKit} {Ω : Type} (e : Eye X Ω)
    (t : ℝ) {A} (x y : State X A) (w : Ω) : ℝ :=
  (e.δ x y t w / t)^2

/-- Mean squared distance over a relative aperture (not normalized for total mass). -/
def relay (i : Bool) (f : Age G) (cost : TimeGroup G → ℝ) : ℝ :=
  ∫ z, (if i then Age.u z else 1) * f z * cost z ∂TimeGroup.kappa G

variable (E : Engine B)

/-- Engine free height ≤ h. -/
structure Free (h : ℝ) {A} (x : State E.X A) : Prop where
  mem : x ∈ (E.free A).dom
  le : -((E.free A).mix 1 1 x) ≤ h

structure Tiny (s : Scale) {A} (x : State E.X A) : Prop extends Free E (s (-10000)) x where
  size : dist x 0 ≤ s 1

structure FarRay (B : Surface G) (s : Scale) (p : Nat.Primes) (r t : ℝ) : Prop where
  good : p ∈ B.good
  size : logPrime p ≤ s 1
  slope : r ∈ Set.Icc (s (-1)) (s 1)
  depth : s (-1) ≤ t

/-- Eye lenses for light states. We ask about only a *pair* of states;
e.g., despite the last clause, we cannot assert full approximate isometry
for arbitrary families of points on either side. -/
structure Lenses : Prop where
  rel {s A} {x y : State E.X A} (hx : Tiny E s x) (hy : Tiny E s y)
      {f : Age G} (hf : 0 ≤ f) (hw : Surface.Short f)
      {t} (ht : 0 < t) (small : ∀ z, f z ≤ t) {i}
      (big : s (-1) ≤ B.D.deg (B.rel f) i) :
    relay i f (fun z => dist x y ^ 2 - blink E.rel t x y z)
      ≤ s (-1) * B.D.deg (B.rel f) i
  axis {s A} {x y : State E.X A} (hx : Tiny E s x) (hy : Tiny E s y)
      {p} (hp : p ∈ B.good) (i) {t} (ht : s (-1) ≤ t) :
    (∫ z, dist x y ^ 2 - blink (E.axis i p) t x y z ∂phaseMeasure G p)
      ≤ s (-1) * logPrime p
  ray {s p r t} (h : FarRay B s p r t)
      {A} {x y : State E.X A} (hx : Tiny E s x) (hy : Tiny E s y) :
    (∫ z, dist x y ^ 2 - blink (E.ray p r) t x y z ∂legMeasure G p) ≤ s (-1)
  /-- Movement on an ordinary leg controls movement at the exceptional ray.
  Gates need not be fixed (even phase dependence allowed): *one* integrable
  error works for all gates reaching the requested depth. -/
  forward {s p r t} (h : FarRay B s p r t)
      {A} {x y : State E.X A} (hx : Tiny E s x) (hy : Tiny E s y)
      {u} (hu : 0 < u) (n : ℤ) :
    ∃ e, 0 ≤ e ∧ Integrable e (legMeasure G p) ∧
      (∫ z, e z ∂legMeasure G p) ≤ s (-1) ∧
      ∀ z (g : Gate A A),
        2*t ≤ u * Surface.rayFactor r (phaseLeg (B.phi p) n z) →
        blink (E.ray p r) t x (push g y) z ≤
          2 * blink E.rel u x (push g y) (phaseLeg (B.phi p) n z) + e z

/-- Usable spool for the engine. -/
structure Reaches (P : Spool B) (ι : P.Y.Embed E.X) : Prop extends P.Rules where
  cheap {A} {x : State P.Y A} {k} (hx : P.Fine x k) : Free E (P.fee x) (ι x)

  /-- Release a relative fog bound to an actual lens measurement when
  the pair of states admits a swapping gate. Cost gets a factor 4. -/
  release {f : Age G} (hf : 0 ≤ f) (hw : Surface.Short f) (i)
      {k t} (hk : 0 < k) (ht : 0 < t)
      (deep : ∀ z, 0 < f z → 8 * k * t ≤ f z)
      {A} {x y : State P.Y A} (hx : P.Fine x k) (hy : P.Fine y k)
      (hs : ∃ g : Gate A A, push g x = y ∧ push g y = x) :
    relay i f (blink E.rel t (ι x) (ι y))
      ≤ 4 * B.D.deg (B.rel f) i * (P.fog i (B.rel f)).gap x y ^ 2

/-- Pressure payload (consumer's hypotheses; producer's goal). -/
structure Power : Prop extends Lenses E where
  spools :
    ∃ (P : ℕ → Spool B) (ι : ∀ n, (P n).Y.Embed E.X),
      (∀ n, Reaches E (P n) (ι n)) ∧
      ∀ {A} (x : State E.X A), Free E 0 x →
      ∀ k ε : ℝ, 0 < k → 0 < ε →
        ∀ᶠ n in UFrame.omega.f, ∃ y : State (P n).Y A,
          (P n).Fine y k ∧ (P n).fee y ≤ ε ∧
          dist (ι n y) x ≤ 10 * dist x 0 ^ 2 / k + ε ∧
          ∀ g : Gate A A, push g x = x → push g y = y

end OAI.NumberTheory.Langlands.BlochKato.Pump
