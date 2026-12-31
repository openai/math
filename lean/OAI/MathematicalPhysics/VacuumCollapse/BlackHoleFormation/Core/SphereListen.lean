module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.EdgeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Coords
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Toll.SphereCap
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stat.Target

/-!
# E-dynamics test

Our E horizon generator dynamics and gain approximate a target
in a polar disk at each turn (`Listen`).

We also include a means of getting there from generic points of
the whole sphere, and strong price separation over angular
distortion. The test uses only the sheet and metric in a way
stable under weak convergence plus sheet tracking — the angular
step derivative is wrt **initial angle**, for example.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching
open SmoothBranching.Bichar SmoothBranching.Geometry SmoothBranching.World Set

open Filter

/-- Index selection problem. We will calibrate at some large order
`j` indicated by the challenge, with contrast proportional to `1/L`.
This interface lets us recover “there is a positive contrast, for all
sufficiently large orders”, by negation. -/
structure Challenge where
  chases : ℝ → ℕ → Prop
  often : ∀ᶠ L in atTop, ∃ᶠ j in atTop, chases L j

/-- Placement and scale for per-turn prices. -/
structure Tune where
  j : ℕ
  L : ℝ
  β : ℝ

def Tune.χ (z : Tune) := 1 / (200 * z.j : ℝ)

structure Tune.Valid (z : Tune) (T : ℝ) : Prop where
  large : 0 < z.j
  wide : 1 ≤ z.L
  scale : z.χ * T ≤ 2 * z.β * z.L

namespace Listen

def height (d : ℝ) := √ (1 - d ^ 2)

/-- Radial log gain (normalized for direct comparison with the HJ
exponent; see `Geometry.Sheet.Front.rate`). -/
def cost (g : Met) (h : Sheet) (s t : ℝ) (x : V 3) :=
  Real.log (h.m g s x t * h.facing s x / h.facing t (h.step g s x t))

def turn (β d : ℝ) (g : Met) (h : Sheet) (s t : ℝ) : Stat.Turn (V 2) where
  go y := d⁻¹ • Toll.row (h.step g s (Toll.cap (d • y)) t)
  cost y := cost g h s t (Toll.cap (d • y)) / β

end Listen

open Listen

/-- Finite-step repulsion & price inequalities. -/
structure Coupon (A b : ℝ) (g : Met) (h : Sheet) (s t : ℝ) : Prop where
  repels : ∀ x, rad x = 1 → x 2 ≤ b → ‖h.jac g t x s‖ < 1 / 100
  price : 1000000 < A ∧ ∀ x, rad x = 1 →
    cost g h s t x ∈ Ioo (0.9 * A) (1.1 * A) ∧ ‖h.jac g s x t‖ < Real.exp (A / 1000)

/-- Open tests for one backward step from `s` to `t`.
South cap is repelling; outside this cap each step lands in
the open north disk or strictly increases height. -/
structure Hit (Q : Stat.Target) (β A d b : ℝ) (g : Met) (h : Sheet)
    (s t : ℝ) : Prop extends Coupon A b g h s t where
  disk : ∃ ε < Q.tol / 2, ∃ a, (turn β d g h s t).Near Q.turn ε a
  rises : ∀ x, rad x = 1 → b ≤ x 2 →
    min (x 2) (height d) < h.step g s x t 2

/-- Success at every turn, in the polar disk of radius `d`.
`b` is a southern latitude. -/
structure Listen (Q : Stat.Target) (z : Tune) (d b T : ℝ) (g : Met) (h : Sheet) : Prop where
  small : d ∈ Ioo (0:ℝ) (1/2)
  south : b ∈ Ioo (-1:ℝ) (-1/2)
  pos : 0 < T
  valid : z.Valid T
  hit : ∀ n : ℤ, Hit Q z.β (z.χ * T) d b g h (-(n * T)) (-(((n+1 : ℤ) : ℝ) * T))

/-- Calibration objective. -/
def Etude (Q : Stat.Target) (c : Challenge) (g : Met) (P : ℝ) : Prop :=
  ∃ z : Tune, ∃ d b T, c.chases z.L z.j ∧ (∃ n : ℕ, 0 < n ∧ P = n * T) ∧
    Listen Q z d b T g (edge g rim stop)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core
