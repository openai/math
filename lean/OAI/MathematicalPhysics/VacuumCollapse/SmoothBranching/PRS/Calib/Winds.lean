module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Calib.Fit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardHouseBoilerPof

/-!
# Wind tables

Before making a detailed port layout we choose twist rates large enough to
beat the crude wave growth, and a chamber radius for placing vertices.

Used in the Link calculation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Calib

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Cyl Filter
open scoped ContDiff

/-- Data controlling raw chamber wave estimates and the layout design.
At segment number `n`, with parameter `t`, `D n t` is roughly the destined
amplification of a relay step on the newest cycle (when active). We insist on
`D` much larger than would be necessary merely for clearance. This simplifies
several estimates: in particular the twists of interest dominate the crude
wave estimate to many orders even at the joins. -/
structure Winds where
  j : ℕ → ℕ
  speed : ℕ → ℝ
  δ : ℕ → ℝ
  M : ℕ → ℝ
  tol : ℕ → ℝ
  D : ℕ → unitInterval → ℝ

/-- Wind schedule eligible for link design. -/
structure Winds.OK (w : Winds) (k : ℕ) (a : Road) (m : Manifest) : Prop where
  high : Tendsto w.j atTop atTop
  tol_pos (n : ℕ) : 0 < w.tol n
  δ_pos (n : ℕ) : 0 < w.δ n
  δ_le {n n' : ℕ} (hl : n ≤ n'+1) (hr : n' ≤ n+1) : w.δ n ≤ m.δ n'
  δ_small (n : ℕ) : w.δ n ≤ 0.09
  one_le_M (n : ℕ) : 1 ≤ w.M n
  speed_hi (n : ℕ) : 100 ≤ w.speed n
  D_cont (n : ℕ) : Continuous (w.D n)
  D_join (n : ℕ) : w.D (n+1) 0 = w.D n 1 / 4
  D_large (n : ℕ) (t : unitInterval) :
      Real.exp (100 * max (w.speed n) (m.toll n)) ≤ w.D n t
  many (n : ℕ) : 100 ≤ w.j n
  deep (n : ℕ) : Signal.loss (w.j n) ≤ k+n
  rate (n : ℕ) : Signal.rate (w.j n) (w.M n) ≤ w.speed n
  air {n : ℕ} {t : unitInterval} {g : Fabric} {T : V 4 → V 4}
      (hs : Sim k a m n t g T (w.tol n)) (hg : IsCd ∞ g) (hT : IsCd ∞ T) (b : Bool) :
      Signal.Air (w.j n) (Signal.loss (w.j n)) (w.M n) (w.speed n)
        (gout b g) (Boiler.Pof b g T)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Calib
