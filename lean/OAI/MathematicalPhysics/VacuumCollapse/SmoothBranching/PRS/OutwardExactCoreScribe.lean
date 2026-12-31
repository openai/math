module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardExactCoreRooms
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Base

/-!
# Mild write-head for Cartesian correction

For the split nonlinear solve across the overlap one needs, on each chamber,
an auxiliary invertible wave operator at the WKB station. Its difference from
the reduced operator is allowed to be large, but zeroth order. Further, at a
nearby metric (not necessarily smooth), it still needs to be invertible after
changing to match the new principal symbol; changes in lower orders are
allowed to be Lipschitz. This file gives precise estimates including the
adjacent regularity level needed to absorb a derivative loss in comparing
inverses. `Scribe` is the interface for using the chamber linear theory.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

@[expose] public section

noncomputable section

open Cyl Render Set Ultra

namespace House

open EAlg WJ

/-- Double principal jet in the `cut` of the gauge constraint, for a prescribed
Hessian of the metric. Background, damping, and radial correction drop out. -/
def cutHigh (g : Ten ℝ) (h : Hess (Ten ℝ)) : Ten ℝ :=
  cutFiber 0 0 g (0, fun i => gaugeFiber 0 (g, h i))

/-- Terms in `band d g u` acting on the Hessian of `u`. -/
def bandPrin (g u : Fabric) : Fabric :=
  gravPrin g u + puncture fun x => cutHigh (g x) (rj2 u x).2

end House

namespace Outward.Exact

open House

/-- A move of negligible size at level `s`. If `G` has echo so does `g`. -/
def SmallMove (B : Budget) (p : Hy ℕ) (G : Hy Fabric) (s : ℕ) (g : Hy Fabric) : Prop :=
  g - G ≺₀g[B, room p univ s] 1

/-- `T` is the writable mild operator on one chamber `A`. Right solvability at
high level and left estimate at one lower level imply bijectivity on the high
graph domain. Quantities asymptotic at arbitrary (internal) scales `a`, `c`.
Uses levels `n` to `n+2`; the roughness threshold for the metric is also `n+2`. -/
structure Writes (B : Budget) (p : Hy ℕ) (d : Hy VField) (G : Hy Fabric)
    (A : Set (V 4)) (n : ℕ) (T : Hy (Fabric → Fabric → Fabric)) : Prop where
  linear {g : Hy Fabric} : SmallMove B p G (n+2) g → Ev (GLin (room p A (n+2)) (T g))
  solve {g f : Hy Fabric} {a : Hy ℝ} : SmallMove B p G (n+2) g →
    f ≲g[B, room p A (n+1)] a →
    ∃ u : Hy Fabric, u ≲g[B, room p A (n+2)] a ∧ Ev (T g u = f)
  estimate {g u : Hy Fabric} {a : Hy ℝ} : SmallMove B p G (n+2) g →
    Ev ((room p A (n+2)).mem u) →
    T g u ≲g[B, room p A n] a →
    u ≲g[B, room p A (n+1)] a
  offset {u : Hy Fabric} {a : Hy ℝ} : Ev ((room p A (n+2)).mem u) →
    u ≲g[B, room p A (n+1)] a →
    T G u - band d G u ≲g[B, room p A (n+1)] a
  lower {j : ℕ} {g h u : Hy Fabric} {a c : Hy ℝ} : j = n ∨ j = n+1 →
    SmallMove B p G (n+2) g → SmallMove B p G (n+2) h →
    g - h ≲g[B, room p univ (j+1)] a →
    Ev ((room p A (n+2)).mem u) → u ≲g[B, room p A (j+1)] c →
    (T g u - bandPrin g u) - (T h u - bandPrin h u) ≲g[B, room p A j] a * c

def Scribe (B : Budget) (p : Hy ℕ) (d : Hy VField) (G : Hy Fabric) : Prop :=
  ∀ (b : Bool) (n : ℕ), 1000000000 ≤ n →
    ∃ T : Hy (Fabric → Fabric → Fabric), Writes B p d G (zone b 0.13) n T

end Outward.Exact

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS
