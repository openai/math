module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Base
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Basic

/-!
# The backdrop cylinder
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching

open Set Kerr

/-- The late cylinder with a canonical extension across infinity. -/
abbrev cyl (d : Backdrop) := stage (Scri.extend d.g)

lemma mem_cylinder {d : Backdrop} {z : V 4} (hz : z ∈ d.cyl.dom) (hp : 0 < x z) :
    z ∈ Cylinder :=
  ⟨lt_of_lt_of_le (by norm_num : -(0.01 : ℝ) < 0) hz.1,
   hp, hz.2.2.trans_lt (by norm_num [show d.cyl.w = wallX from rfl, wallX])⟩

lemma cyl_g_eq (d : Backdrop) {z : V 4} (h : 0 < x z) : d.cyl.g z = d.g z :=
  Scri.extend_pos d.g h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop
