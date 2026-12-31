module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.PlusInverse
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Static

/-!
# Model generators are vertical
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Kerr
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {p z : V 4} (hp : ‖p‖ < 1/100) (hz : x z = 0)
include hp hz

lemma normal_scri : Scri.normal (g p) z = tx 1 0 := by
  have hb : x z ∈ band := by rw [hz]; constructor <;> norm_num
  change (g p z)⁻¹ *ᵥ covX z = _
  rw [raise_x hp hb, hz, s_far _ (by norm_num)]
  simp [frameVec, dpolar, q, c, hz, P, A]

lemma gen_scri : Scri.gen (g p) z = tx 1 0 := Scri.gen_vertical (normal_scri hp hz)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model
