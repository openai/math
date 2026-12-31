module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.EGain.Base

/-!
# Marked actual profiles

The profile witnesses of `API.solve` may be taken from specified actual
generators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.EGain

set_option autoImplicit false

@[expose] public section

noncomputable section

open Filter Bichar Graph
open Graph.HJ (seam)
open scoped Topology

/-- Projectively lifted horizon generator. -/
def gen (G : Horizon) (x : V 3) (t : ℝ) : Phase :=
  lift G.toRadGraph t (G.flow (t, x))

/-- Actual cumulative log gain along a fixed horizon generator. -/
def total (ge : Met) (G : Horizon) (T : ℝ) (a : V 3) (n : ℕ) :=
  cost ge (seam T n) (gen G a (seam T n)) 0

class ActualAPI : Prop where
  solve {ge g g₀ G m o T χ v depth}
    (h : Ready ge g g₀ G m o T χ v depth)
    {target} (pin : SharpPin g G T (lift m.r 0 m.src) target)
    {a} (ha : rad a = 1) (ne : a ≠ G.star) :
    let U := total ge G T a
    let W := total ge G T G.star
    Costs ge G T U W depth ∧
      ((fun n => U (n+1) - U n - target n) =O[atTop] rr) ∧
      Tendsto (fun n => W (n+1) - W n) atTop (𝓝 (χ * T))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.EGain
