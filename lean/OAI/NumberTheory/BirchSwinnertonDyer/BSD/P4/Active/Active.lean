module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Active.Normal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Slice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Active.Lift

/-!
# Motion theorem

On a point window with active axes, a flow for the test exists, coherent
with horizontal maps and normalized at the scalar reference.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Active
open P3

variable {C : Context} {A : Finset ℝ} {U : C.R.sat.C} {t : Mask.Test C.R A U}
  {W : WX C} {i : W.α}
  (h : Active t W i)

include h

theorem motion : ∃ m : Flow t W i, m.Coherent ∧ m.Normal := by
  exact h.pulse.motion

def flow : Flow t W i := h.motion.choose

theorem coherent : h.flow.Coherent := h.motion.choose_spec.1

theorem normal : h.flow.Normal := h.motion.choose_spec.2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Active
