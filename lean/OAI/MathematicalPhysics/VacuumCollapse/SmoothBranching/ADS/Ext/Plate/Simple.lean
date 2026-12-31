module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Frame
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits

/-!
# Simple drift checks

Germ congruence and the empty patch.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Simple

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Ultra

variable [Zoom]

theorem slit_nhds {z : Pt K} (hz : z ∈ slit) : slit ∈ nhdsZ z := by
  obtain ⟨p, h⟩ := exists_exact hz
  filter_upwards [disc_mem_nhdsZ p] with x hx
  exact (show ExactPrice p x.2 by simpa using h.add (mem_disc.mp hx).snd).low.ne_zero

open Filter in
theorem drift_congr {F F' G G' : Fn K} {z : Pt K}
    (h : F =ᶠ[nhdsZ z] F') (i : G =ᶠ[nhdsZ z] G') :
    drift F G z = drift F' G' z := by
  have ex : dx F z = dx F' z := funext fun _ => difZ_congr h _
  have ep : dp F z = dp F' z := funext fun _ => difZ_congr h _
  rw [drift, drift, charVec, charVec, ex, ep, difZ_congr i]

theorem drift_blank (z) : drift 0 pPhi z = 0 := by
  have ex : dx 0 z = 0 := funext fun _ => difZ_const 0 _ _
  have ep : dp 0 z = 0 := funext fun _ => difZ_const 0 _ _
  rw [drift, charVec, ex, ep, neg_zero]
  refine (difZ_congr_line ?_).trans (difZ_const (pPhi z) z 0)
  apply Filter.Eventually.of_forall
  intro t
  simp [pPhi, Hall.pPhi, show (Fin.cons 1 0 : Fin 4 → K) 2 = 0 from rfl]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Simple
