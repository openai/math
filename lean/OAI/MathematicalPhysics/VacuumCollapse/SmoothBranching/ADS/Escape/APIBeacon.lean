module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape.APIPen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIStage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonSense

/-!
# Positivity on the roots

The desired conclusion of the escape function construction in
ADS `yescape`, expressed using `wind`. See also `Pen`.

Note we use the actual solder on each side, including in the wall
inequality (where we just ask to use one side and provide jump
bounds).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Action Micro Ultra RM Years
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- Frequency height (round). -/
def height (j : Site) (p : V 4) : ℝ :=
  rad (space (j.freq p))

/-- Near the cone. -/
def waterfront (j : Site) (p : V 4) : Prop :=
  abs (|tick p| - height j p) < 0.02 * height j p

/-- Signed defining function `sτ − h` in chart. -/
def ripple (s : Sense) (e : ESU → Mat 4 4) (r : Patch) (z : PS 4) : ℝ :=
  let co := e (r.pt z.1)
  s.val * tick z.2 -
    hroot (coᵀ * ESU.eta * co) s (space (r.freq z.1 *ᵥ z.2))

variable [Request] [Design]

/-- Solder on each side, using the circle representative of time. -/
def mast [Moment] (f : ESU → Phase) (b : Bool) (y : ESU) : Mat 4 4 :=
  let z : ESU := (foldTime y.1, y.2)
  if b then (f z).solder else otherSolder f z

variable [Scene] [Span]

/-- The escape certificate is positive on the actual roots
and satisfies all the side conditions. -/
structure Beacon (f : Hy (ESU → Phase)) (P : Hy Pen) : Prop where
  policy : Policy P
  stitch (j : Hy Site) (hj : Ev j.active) : Stitch P j (mast f)
  agree : Ev (∀ j : Site, j.active → ∀ p, waterfront j p → P.diff j p = 0)
  root : Ev (∀ j : Site, j.active → ∀ s p, waterfront j p →
    ripple s (mast f j.side) j.s (j.x, p) = 0 →
    P.margin j * N ^ (-kap / 1000) * |tick p| ≤
      blow (P.q j.s) (ripple s (mast f j.side) j.s) (j.x, p))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Escape
