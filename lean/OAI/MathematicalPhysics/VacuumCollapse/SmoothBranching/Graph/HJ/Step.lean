module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Char
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Mixed.Mixed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Lift.Lift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Iteration
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm

/-!
# Mixed estimates sufficient to run the graph transform

The hypotheses here concern the characteristic flow in mixed coordinates,
for blocks of length `T` (and slabs extending somewhat beyond). Along with
barriers for height control they suffice for the ancient Hamilton–Jacobi
construction (Ai2.2, Aj2.2).

At final time of a block the crucial estimate is bunching, expressing that
the fibre sensitivity of the outgoing fibre is small compared to any
possible base expansion of the backward map. We only require bunching
through a given order `L`, except on a cap where we need extra regularity.
Importantly, **there is no zeroth-order bunching requirement**; this
allows for neutral dynamics in height at the source.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ

set_option autoImplicit false

@[expose] public section

open Set Filter
open scoped ContDiff

namespace Step

open Mixed Lift

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "Y" => Fiber X
local notation "Q" => ℝ × X × Y

/-- Low-order bounds at a point of a slab. -/
structure Slab (L : ℕ) (B : ℝ) (v : Q → X × Y) (q : Q) : Prop where
  valid : Valid v q
  ball : ‖mixX v q‖ < 10
  cdX : ContDiffAt ℝ L (mixX v) q
  cdY : ContDiffAt ℝ L (mixY v) q
  jetX : jnorm L (mixX v) q ≤ B
  jetY : jnorm L (mixY v) q ≤ B
  small : 2 * B * ‖dy (mixX v) q‖ ≤ 1 / 2

/-- Extra bounds at a seam point. -/
structure Seam (L : ℕ) (cap : Set X) (v : Q → X × Y) (q : Q) : Prop where
  bunch (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ L) :
    ‖dy (mixY v) q‖ * (2 * ‖dx (mixX v) q‖) ^ j ≤ 1 / 4
  contract : q.2.1 ∈ cap → 2 * ‖dx (mixX v) q‖ ≤ 1
  momentum : ‖(mixY v q).2‖ ≤ 1
  maps : q.2.1 ∈ cap → mixX v q ∈ cap

/-- Hypotheses for a single block, apart from high jets. -/
structure Block (L : ℕ) (B T : ℝ) (cap : Set X) (v : Q → X × Y) : Prop where
  slab {t : ℝ} : t ∈ Ioo (-T) (3 * T) →
    ∀ {x : X}, ‖x‖ < 10 → ∀ {y : Y}, ‖y‖ ≤ 1 → Slab L B v (t, x, y)
  seam : ∀ {x : X}, ‖x‖ < 10 → ∀ {y : Y}, ‖y‖ ≤ 1 → Seam L cap v (T, x, y)

/-- Additional high-order bounds, used only at seams on the cap and
sufficiently deep toward the past. -/
structure High (C : ℕ → ℝ) (v : Q → X × Y) (q : Q) : Prop where
  cdX : ContDiffAt ℝ ∞ (mixX v) q
  cdY : ContDiffAt ℝ ∞ (mixY v) q
  jetX (j : ℕ) : jnorm j (mixX v) q ≤ C j
  jetY (j : ℕ) : jnorm j (mixY v) q ≤ C j

end Step

class Steps : Prop where
  /-- Run the graph transform from the infinite past.

  The final bounds (and hence the required strength of the barriers)
  are uniform in terms of the low-order mixed-map bounds. -/
  solve (J : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    ∃ K ≥ (1 : ℝ), ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      [FiniteDimensional ℝ X] {τ : ℝ} {H : ℝ × X × Fiber X → ℝ}
      {cap : Set X} {T : ℝ} {a : ℝ → X × ℝ},
      Reg τ H → 1 ≤ J → 0 < T → (∀ x ∈ cap, ‖x‖ < 10) →
      Barriers τ H (Iic T) K a →
      (∀ k, Step.Block (J + 1) B T cap (shift (seam T k) (char τ H))) →
      ∀ C : ℕ → ℕ → ℝ, (∀ j, Slow atTop Nat.cast (C j)) →
      (∀ᶠ k in atTop, ∀ x ∈ cap, ∀ y : Fiber X, ‖y‖ ≤ 1 →
        Step.High (C · k) (shift (seam T k) (char τ H)) (T, x, y)) →
      ∃ u, Output τ H J T cap K u

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ
