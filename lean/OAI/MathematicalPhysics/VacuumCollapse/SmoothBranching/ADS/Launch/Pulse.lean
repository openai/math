module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas.PastLaunchCanvasEmpty
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastLaunchUpdate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Reference launch: the pulse

A finite-precision marker at the reversal disk (ADb, in particular
ADb1–ADb3). In addition to
centering a pulse on a shrinking annulus, we put in conormal estimates
and a lower bound on actual quadratic angular energy (in these
coordinates, relative to the smooth comparison and normalized as
for the reversal method).

* Coordinates of the launch, clock increasing toward the **past**.
* Witness on a short slab, so we can assert ordinary ambient jets.
  In the headline result it is the launch **disk** with a germ along
  it that we relate to the development; we needn't assert an embedding
  of this entire witness slab.
* Here we give the pulse chart and density formulas directly with
  ordinary parameters. In the sparse-scale setting, at the launch
  disk, these are just the `chart` and `launchDensity` of `Spark`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch

set_option autoImplicit false

@[expose] public section
noncomputable section

open Canvas
open scoped ContDiff Real Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

namespace Pulse

/-- Tolerance (as for early comparison). -/
def eps (k : ℕ) : ℝ := (k + 1000 : ℝ)⁻¹

def slab (r : ℝ) : Set (V 4) :=
  {p | |p 0 - r| ≤ r / 10 ∧ rad (sp p) ≤ π / 2}

/-- Retarded time. -/
def ret (p : V 4) : ℝ := p 0 - rad (sp p)

/-- Chart scaling retarded time, centered at p. -/
def zoom (m : ℝ) (p q : V 4) : V 4 :=
  let y := sp p + sp q
  tx (rad y + ret p + Real.sqrt (ret p ^ 2 + m ^ 2) * q 0) y

/-- Energy measurement on the disk. -/
def density (m r : ℝ) (z fill : V 4 → Mat 4 4) (θ : V 3) : ℝ :=
  ∫ a in -(r / 20)..(r / 20),
    (r - a)^2 * scrSq (scrTF θ (pd 0 (z - fill) (tx r ((r - a) • θ)))) / m

structure Marked (k : ℕ) (m r : ℝ) (z fill : V 4 → Mat 4 4) : Prop where
  positive : 0 < m
  inner : m ^ eps k ≤ r
  outer : r ≤ eps k
  valid : ∀ p ∈ slab r, Valid 1 ∞ z p
  comparison : ∀ p ∈ slab r, Basic 1 ∞ fill p
  small : ∀ p ∈ slab r, jnorm k (fill - emptyMetric) p ≤ eps k
  away : ∀ p ∈ slab r, r/8 ≤ |ret p| → jnorm k (z - fill) p ≤ m ^ (1 - eps k)
  front : ∀ p ∈ slab r, |ret p| ≤ r/4 →
    jnorm k ((z - fill) ∘ zoom m p) 0 ≤ m ^ (1 - eps k)
  signal : ∃ θ : V 3, rad θ = 1 ∧ r ≤ density m r z fill θ

end Pulse

/-- The metric displays the reference-launch pulse to precision k. -/
def Pulse (k : ℕ) (m r : ℝ) (z : V 4 → Mat 4 4) : Prop :=
  ∃ fill, Pulse.Marked k m r z fill

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch
