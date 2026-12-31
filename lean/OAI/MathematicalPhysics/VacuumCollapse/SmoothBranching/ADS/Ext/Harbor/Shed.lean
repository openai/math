module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.HarborClock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Morn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCalendar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Outer

/-!
# Carrying back the outer metric

After the outer construction we have its exact solution even near
the screen. `Shed` is this solution in the (unrounded) clocks and
coordinates of the compact construction, still in its future orientation.
Here we describe the real data and the properties brought back:

* `Shed.RawOK`: real properties;
* `Port.Safe`: properties over the zoom field, for early or late use;
* `Shed.Start`: conclusions for the block.

See the ADS `rattach` attachment.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra ZoomCalc
open scoped ContDiff Matrix Matrix.Norms.Elementwise

set_option genSizeOf false
set_option genInjectivity false

/-- A lookup of the fixed real data and the price of its base scale.
Price 1 in the block setting and 0 for a late-stage zoom. -/
structure Port where
  world : Hy UIdx
  dw : ℝ

def standard : Port := ⟨fun [u : UIdx] => u, 1⟩

def Port.atWorld {α : Type} (p : Port) (x : Hy α) : Hy α := fun [_] => @x p.world

/-- The shelter: real compact portion of the global exterior. Cartesian
compact units; clocks for the passage out to body coordinates. -/
class Shed [Request] [Design] [Block] where
  g : Hy (V 4 → Mat 4 4)
  clock : Hy HarborClock

variable [Request] [Design] [Block]

open Stage Desk Classical in
def scenario [Forecast] [Stage.Script] [Zoom] [Desk] [Compact] [Scenario] : Port :=
  ⟨Scenario.world, if Late then 0 else 1⟩

variable [Bell] [AlmanacTables] [Morn] [Shed]

def period [UIdx] : ℝ := AlmanacTables.multiple * (2 * Real.pi / Bell.slow)

namespace Shed

open Ax

variable [UIdx]

def bay : Set (V 4) :=
  {x | 0 < srad x ∧ srad x ∈ Set.Icc
    (3 + Morn.heightR ((srad x)⁻¹ • sp x) + 12 * d ^ width) 4.36}

structure RawOK : Prop where
  clock_good : clock.Good
  metric : ∀ x ∈ bay, Coord.IsMetricAt ∞ g x
  lorentz : ∀ x ∈ bay, Lorentz (g x)
  ricci : ∀ x ∈ bay, Coord.ricci g x = (-3 * m^2) • g x
  periodic : ∀ x ∈ bay, g (shiftT period x) = g x

end Shed

open AxK

namespace Port

variable [Zoom] (p : Port)

def d : K := K.of (p.atWorld ADS.d)
def h : K := K.of (p.atWorld ADS.h)
def s : K := K.of (p.atWorld photonWidth)
def m : K := K.of (p.atWorld ADS.m)

/-- Power of `d`. -/
def pow (e : ℝ) : K := K.of (p.atWorld (ADS.d ^ e))

def gap : K := p.pow width
def multiple : K := K.of (p.atWorld AlmanacTables.multiple)
def cutgap : K := K.of (p.atWorld AlmanacTables.gap)
def slow : K := K.of (p.atWorld Bell.slow)
def step : K := 2 * K.pi / p.slow
def period : K := p.multiple * p.step

def height : KV 3 → K := shadowZ _ _ (p.atWorld Morn.heightR)
def shed : Pot := shadowZ _ _ (p.atWorld Shed.g)

/-- Domain of `shed` in compact Cartesian units. -/
def bay : Set (KV 4) :=
  {x | 0 < srad x ∧ srad x ∈ Set.Icc (3 + p.height (sdir x) + 13 * p.gap) 4.35}

/-- Spatial, longitude and slow time fees. -/
def w : ℝ := p.dw * width
def azimuth : ℝ := p.dw * ADS.s 271
def delay : ℝ := p.dw * ADS.s 350

/-- Period lattice: available periods of block models.
Every integral multiple, short period for early stages. -/
def Time (δ : K) : Prop :=
  ∃ z, IntK z ∧ (δ = z * p.period ∨ (p.dw = 1 ∧ δ = z * p.step))

structure Safe : Prop where
  /-- The order of magnitude at the heart of the slow clock. -/
  slow_mem : p.slow ∈ Set.Icc (p.m / 10) (10 * p.m)
  height_model : ModelsOn p.height (p.atWorld Morn.heightR) heightDom
  height_tame : TameZ (p.atWorld Morn.heightR) heightDom
  height_hol : ∀ n ∈ heightDom, Hol p.height (disc p.azimuth n)
  height_size : ∀ n, n ⬝ᵥ n = 1 →
    p.height n ∈ Set.Icc (0.05 * p.s) ((0.24 - 1.9 * p.pow (ADS.s 270)) * p.s)
  model : ModelsOn p.shed (p.atWorld Shed.g) p.bay
  tame : TameZ (p.atWorld Shed.g) p.bay
  /-- Jointly allow motions by longitude and by slow time. -/
  hol : ∀ x ∈ p.bay,
    Hol (fun q : KV 4 × K × K => p.shed (shiftT (q.2.2 / p.slow) (rot q.2.1 q.1)))
      (disc p.w x ×ˢ (disc p.azimuth 0 ×ˢ disc p.delay 0))
  symm : ∀ x ∈ p.bay, (p.shed x).IsSymm
  ricci : ∀ x ∈ p.bay, EE.Spot.ricci p.shed x = (-3 * p.m^2) • p.shed x
  periodic : ∀ x ∈ p.bay, ∀ δ, p.Time δ → p.shed (shiftT δ x) = p.shed x
  close : ∀ x ∈ p.bay, ∀ j ≤ 2, ∀ v, Cart.size v ≤ 1 →
    Cart.size (iterZ j (p.shed - Screen.schwarz 1) x v) ≤ p.pow (ADS.s 280)
  /-- Near axial and stationary to the high, near-tidal precision. -/
  variation : ∀ x ∈ p.bay, srad x ≤ 3.4 → ∀ t z,
    Cart.size (p.shed (shiftT t (rot z x)) - rotM z * p.shed x * (rotM z)ᵀ)
      ≤ p.pow (1.9 * ADS.s 800)
  /-- Radial/other-coordinate cross terms on the equatorial plane. -/
  equator : ∀ q ∈ polarDom, q 3 = 0 → q 2 ≤ 3.4 → polar q ∈ p.bay →
    ∀ i, i ≠ 2 → |chart polar p.shed q 2 i| ≤ p.pow (1.9 * ADS.s 800)

end Port

class Shed.Start : Prop where
  raw : Ev Shed.RawOK
  safe : standard.Safe
  lit : ∀ x ∈ standard.bay, srad x ≤ 3.99 →
    Price (0.7 * s 800) (standard.shed x - Morn.lit x)
  /-- Higher order estimates in the exit overlap. -/
  far : ∀ x, srad x ∈ Set.Icc 3.2 4.35 → ∀ j ≤ s 210, ∀ v, Price 0 v →
    Price (2 * T.hVal) (iterZ j (standard.shed - kerr) x v)

/-! ## Exit

Find the global metric on returning via the clocks.
-/

class Shed.Exit [G.Outer] : Prop where
  mass : Ev (Shed.clock.mass = G.Outer.mass)
  time : Ev (Shed.clock.a * G.Outer.period / m = period)
  wraps : Ev (∃ z : ℤ, Shed.clock.b * period = z * (2 * Real.pi))
  overlap : Ev (∀ x, Ax.srad x ∈ Set.Icc 4.32 4.35 →
    Coord.pullback Shed.clock.screw Shed.g x =
      (Real.cos (m * Ax.srad x) ^ 2)⁻¹ • G.Outer.g (m • x))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor
