module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Short segment tests for ray-flow comparison

Physical Cartesian coordinates.
Tests for V.D13, Xd3, Re4 and then the deck optical comparison Rf.
The `Scale` collects parameters used over a region. The
`Test` is local with explicit footprint. Regularity
(e.g., through 52 metric derivatives) is to be imposed separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise

local notation "X" => V 4
local notation "G" => X → Mat 4 4

structure Scale where
  r : ℝ
  η : ℝ
  K : ℝ
  e : ℝ

/-- Small gains and gap of scales, with quantitative requirement `m`. -/
structure Scale.Good (s : Scale) (m : ℕ) : Prop where
  K_gt : 1 < s.K
  r_pos : 0 < s.r
  r_lt : s.r < 1
  log : |Real.log s.r| ≤ s.K
  gap : s.r * s.K ^ m < s.η
  η_le : s.η ≤ s.r ^ (0.99 : ℝ)
  e_pos : 0 < s.e
  gain : s.e * s.K ^ m < 1

def Scale.pairRadius (s : Scale) : ℝ := s.η ^ 2 / s.r

def Scale.shiftRadius (s : Scale) : ℝ := s.r ^ (0.08 : ℝ)

/-- Radius covering the evaluation points in a test. -/
def Scale.reach (s : Scale) : ℝ := s.pairRadius + s.shiftRadius + 2 * s.η

/-- Normalized increment. -/
def osc (s : Scale) (g₀ g₁ : G) : G := fun x => s.r⁻¹ • (g₁ x - g₀ x)

/-- Full difference of Ricci tensors (not normalized). -/
def ricDiff (g₀ g₁ : G) : G := Coord.ricci g₁ - Coord.ricci g₀

def mean (s : Scale) (f : X → ℝ) (v z : X) : ℝ :=
  ∫ t in (0 : ℝ)..1, f (z + (t * s.η) • v)

/-- Translating the short segment does not change the average much. -/
def Stable (s : Scale) (z : X) (f : X → ℝ) : Prop :=
  ∀ v u : X, 1 ≤ ‖v‖ → ‖v‖ ≤ 2 → ‖u‖ ≤ s.shiftRadius →
    |mean s f v (z + u) - mean s f v z| < s.e

structure Single (s : Scale) (z : X) (f : G) : Prop where
  jet : jnorm 50 (fun u => f (z + s.r • u)) 0 < s.K
  stable : ∀ i j, Stable s z fun x => f x i j

structure Test (s : Scale) (g₀ g₁ : G) (z : X) : Prop where
  osc : Single s z (osc s g₀ g₁)
  ric : Single s z (ricDiff g₀ g₁)
  pair : ∀ w : X, ‖w‖ ≤ s.pairRadius →
    ∀ i j k l, Stable s z (fun x =>
      Kernel.osc s g₀ g₁ x i j * Kernel.osc s g₀ g₁ (x + w) k l)

namespace Scale.Good
variable {m : ℕ} {s : Scale}

theorem K_pos (h : s.Good m) : 0 < s.K := lt_trans zero_lt_one h.K_gt

theorem η_pos (h : s.Good m) : 0 < s.η :=
  lt_trans (mul_pos h.r_pos (pow_pos h.K_pos m)) h.gap

theorem shiftRadius_pos (h : s.Good m) : 0 < s.shiftRadius :=
  Real.rpow_pos_of_pos h.r_pos _

theorem pairRadius_pos (h : s.Good m) : 0 < s.pairRadius :=
  div_pos (sq_pos_of_pos h.η_pos) h.r_pos

theorem reach_pos (h : s.Good m) : 0 < s.reach :=
  add_pos (add_pos h.pairRadius_pos h.shiftRadius_pos) (mul_pos zero_lt_two h.η_pos)

theorem mono (h : s.Good m) {n : ℕ} (hle : n ≤ m) : s.Good n :=
  let step := pow_le_pow_right₀ h.K_gt.le hle
  { h with
    gap := lt_of_le_of_lt (mul_le_mul_of_nonneg_left step h.r_pos.le) h.gap
    gain := lt_of_le_of_lt (mul_le_mul_of_nonneg_left step h.e_pos.le) h.gain }

end Scale.Good

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Kernel
