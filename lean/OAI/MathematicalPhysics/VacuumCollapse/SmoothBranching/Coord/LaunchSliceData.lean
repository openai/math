module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Data.LaunchVac

/-!
# Coordinate-time slice data
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord

set_option autoImplicit false
@[expose] public section

noncomputable section

open Filter Topology

/-- Induced Cauchy data. Convention: positive time direction of coordinate chart
(so, on quiet caps, *outward*). Use for sliced metrics. -/
def sliceData (g : V 4 → Mat 4 4) (t : ℝ) : Data := fun x =>
  (sliceMetric (g (tx t x)), second g (tx t) x (sliceNormal (g (tx t x))))

lemma sliceData_congr [SecondAPI] {g g' : V 4 → Mat 4 4} {t : ℝ} {x : V 3}
    (h : g =ᶠ[𝓝 (tx t x)] g') : sliceData g t x = sliceData g' t x := by
  unfold sliceData
  rw [second_congr h EventuallyEq.rfl, h.eq_of_nhds]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord
