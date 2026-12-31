module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lock.Data
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeVapor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PaletteAPI

/-!
# Matching laws

Reflecting proof; ADS `imech`, especially lock and freeze.
Here is scalar level matching, first with frozen masses and
flat potential, then in situ on the full layout.

* In the full problem ordinary sites match the primary;
  this is coupled by the gas potentials.
* The level is not known a priori, so in the frozen problem
  we use a prediction from a buffer solve.
* Comparison (`freeze`, `gap`) holds on sector interiors,
  as does slow interpolation (`plays`).
* Linear inversion for this matching problem (`solve`),
  preserving slowness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lock

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section

open ZoomCalc WGeo
open Vapor (light)
open Mem (Port road)
open Script (port t inset)

variable [Request] [Design] [Block] [Loom] [Vapor] [Mem.Palette] [Ice]

/-- Frozen matching as a function of port and route. -/
class IceLaw : Prop where
  bound {p : Port} {t} : p.Admits → t ∈ road → |Ice.mass p t - 1| ≤ light / 10
  balance {p : Port} {t} : p.Admits → t ∈ road →
    Ice.D = Vapor.flat (Ice.mass p t) + level p t (Ice.mass p t)
  start {p p' : Port} : p.Admits → p'.Admits → p.ell = p'.ell → p.ts = p'.ts →
    Ice.mass p 0 = Ice.mass p' 0
  lifts : LiftsOn (Function.uncurry Ice.mass) ({p : Port | p.Admits} ×ˢ road)
  arc {p : Port} {t : K → K} : p.Admits → Arc t → (∀ z ∈ delta, t z ∈ road) →
    (∀ z ∈ delta, Price (c 34) (t z - t 0)) →
    Arc (fun z => Ice.mass p (t z)) ∧
    ∀ z ∈ delta, Price (c 32) (Ice.mass p (t z) - Ice.mass p (t 0))
  slope {p : Port} {t σ} : p.Admits → t ∈ road → |σ - 1| ≤ light / 2 →
    ExactPrice 0 (difZ Vapor.flat σ 1 + difZ (level p t) σ 1)

variable [Book] [Prime] [Script] [Foundry]
open Foundry

/-- Full matching and linear inversion, away from sector edges
with slowness and comparison. -/
class FoundryLaw : Prop where
  zero : mass 0 = light
  bound (i : Site) : i ≠ 0 → |mass i - 1| ≤ light / 10
  lifts : Lifts mass
  palindrome (i : Site) : mass i.flip = mass i
  price_D : Price 0 D
  balance (i : Site) : i ≠ 0 →
    D = Vapor.pot mass 0 i + level (port i) (t i) (mass i)
  primary : D = Vapor.pot mass 0 0 + (Prime.stem.b + light * gasH primaryβ)
  freeze (i : Site) : i ≠ 0 → mon (-0.7 * Jj) ≤ inset i →
    Price (0.03 * Jj) (mass i - Ice.mass (port i) (t i))
  gap (i : Site) : i ≠ 0 → mon (-0.7 * Jj) ≤ inset i →
    Price (0.03 * Jj) (Vapor.gap mass 0 i - Ice.mass (port i) (t i))
  plays (i : Site) : i ≠ 0 → mon (-0.7 * Jj) ≤ inset i →
    PlaysAt (0.5 * Jj) i mass
  solve {b : ℝ} {ζ : Site → K} : Lifts ζ → Price b ζ →
    ∃ (w : Site → K) (dD : K), Lifts w ∧ Price b w ∧ Price b dD ∧ w 0 = 0 ∧
      (∀ i, i ≠ 0 → mon (-0.7 * Jj) ≤ inset i →
        PlaysAt (0.30 * Jj) i ζ → PlaysAt (0.30 * Jj) i w) ∧
      ∀ i, Vapor.dpot mass w i + ζ i + difZ (level (port i) (t i)) (mass i) 1 * w i = dD

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Lock
