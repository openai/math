module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastLaunchUpdate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryBuilderPiece
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Launch slabs

This file contains conventions for a solution in a short macroscopic time
slab near launch (`deck`); the clock is oriented toward the physical past.
Compact metric representatives, normalized on wall tangents.

We use a sparsely separated regime of scales (every power of one dominates
the next). `m` is the conversion factor from core units. In particular
`m` is far below the width `r2` of the slabs used to measure the pulse here.
Jets are at every fixed order, allowing losses in a budget (e.g., `b0`:
arbitrary inverse powers of the launch radius `r0`).

* `Spark`: input pulse in a wider slab. Includes conormal control (see
  `Con`) through the slab; we also use exact agreement for sufficiently
  negative `u`.
* `launchDensity`: a measurement of the angular density by a quadratic
  integral through the pulse.
* `EqualClose`: an update (`Move`) of the exterior that is also close on
  the `m` scale.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch

set_option autoImplicit false

@[expose] public section

noncomputable section

open Ultra Filter Canvas
open scoped ContDiff Real Matrix Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-- Retarded coordinate in macroscopic units. -/
def u (p : V 4) : ℝ := p 0 - rad (sp p)

def du (p : V 4) : V 4 := tx 1 ((-(rad (sp p))⁻¹) • sp p)

/-- Normalized on boundary tangents. -/
def Normalized (g : V 4 → Mat 4 4) (p : V 4) : Prop :=
  rad (sp p) = π / 2 → Induces p (g p) 1

variable [Request] [Design]

section
variable [Moment]

def slab (L : ℝ) : Set (V 4) :=
  {p | |p 0 - r0| ≤ L ∧ rad (sp p) ≤ π / 2}

abbrev sparkSlab := slab (r0 / 10)
abbrev deck := slab (100 * r2)

/-- Port at launch, for use with a metric valid across `deck`. -/
def port (g : V 4 → Mat 4 4) : Port where
  W := wall 1 g
  S := {p | p 0 = r0 ∧ rad (sp p) ≤ π / 2}
  t p := p 0 - r0

def w (p : V 4) : ℝ := Real.sqrt (u p ^ 2 + m ^ 2)

/-- A chart centered at `p`, scaling only the retarded direction. -/
def chart (p q : V 4) : V 4 :=
  let y := sp p + sp q
  tx (rad y + u p + w p * q 0) y

@[simp] theorem u_chart (p q : V 4) : u (chart p q) = u p + w p * q 0 := by
  rw [u, chart]
  simp only [tx_zero, sp_tx]
  ring

@[simp] theorem sp_chart (p q : V 4) : sp (chart p q) = sp p + sp q := sp_tx ..

@[simp] theorem chart_zero (p : V 4) : chart p 0 = p := by
  simp only [chart, u, sp_zero, add_zero, Pi.zero_apply, mul_zero, add_sub_cancel, tx_sp]

theorem m_le_w (p : V 4) : m ≤ w p :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

theorem w_pos (p : V 4) : 0 < w p := m_pos.trans_le (m_le_w p)

theorem abs_u_le_w (p : V 4) : |u p| ≤ w p := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Density convention. Freeze macroscopic time `s`; for unit `θ`
integrate over the front in the retarded coordinate `a`. -/
def launchDensity (g fill : V 4 → Mat 4 4) (s : ℝ) (θ : V 3) : ℝ :=
  ∫ a in -(r0 / 20)..(r0 / 20),
    (s - a)^2 * scrSq (scrTF θ (pd 0 (g - fill) (tx s ((s - a) • θ)))) / m

theorem launchDensity_nonneg (g fill : V 4 → Mat 4 4) (s : ℝ) (θ : V 3) :
    0 ≤ launchDensity g fill s θ :=
  intervalIntegral.integral_nonneg (by linarith only [r0_pos]) fun _ _ =>
    div_nonneg (mul_nonneg (sq_nonneg _) (scrSq_nonneg _)) m_pos.le

end

variable [Scene]

abbrev bh : Budget := .poly 0 h⁻¹
abbrev b0 : Budget := .poly 0 r0⁻¹
abbrev b1 : Budget := .poly 0 r1⁻¹
abbrev bM : Budget := .poly 0 M⁻¹

/-- Pointwise conormal jet bound. Near the pulse, use `(u,x)`
derivatives, charging one `w⁻¹` per `u` derivative. Away, ordinary jets. -/
structure Con {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : Budget) (A : Hy ℝ) (f : Hy (V 4 → F)) (p : Hy (V 4)) : Prop where
  front : Ev (|u p| ≤ r0 / 4) → AllJetAt b A (f ∘ chart p) 0
  away : Ev (r0 / 8 ≤ |u p|) → AllJetAt b A f p

/-- Solution on the wider slab, to be used to start a launch family.
`g` exterior, `fill` smooth comparison, `z` pulsing metric. -/
structure Spark (g fill z : Hy (V 4 → Mat 4 4)) : Prop where
  valid : Ev (∀ p ∈ sparkSlab, Valid 1 ∞ z p)
  agree : Ev (∀ p ∈ sparkSlab, u p ≤ -r2 → z =ᶠ[𝓝 p] g)
  cost {p : Hy (V 4)} : Ev (p ∈ sparkSlab) → Con b0 m (z - fill) p
  rel {p : Hy (V 4)} : Ev (p ∈ sparkSlab ∧ |u p| ≤ r0 / 100) → Con b0 m (z - g) p

/-- A close change of exterior (`Move`). -/
structure EqualClose (g y : Hy (V 4 → Mat 4 4)) : Prop where
  move : Ev (Move g y)
  normal : Ev (∀ p : V 4, |p 0| ≤ 8 * r0 → Normalized y p)
  cost {p : Hy (V 4)} : Ev (|p 0| ≤ 8 * r0 ∧ rad (sp p) ≤ π / 2) →
    AllJetAt bM m (y - g) p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch
