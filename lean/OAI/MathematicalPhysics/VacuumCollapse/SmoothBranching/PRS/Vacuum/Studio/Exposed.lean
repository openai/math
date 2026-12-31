module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Studio.Kino
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Wave.Person
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.AngularStandard

/-!
# The tape's explicit locality inputs

For studying exact dependence, we can look into the algorithm:
there is an ordinary choice of operations with specified footprints.
This file doesn't involve any statistical estimates or even any
assumptions on the input.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Studio

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Micro Render Stat Stat.D
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

class Exposed [Tape] [Wave.Data] [Duhamel] : Prop where
  how : ∃ (op : ℝ → Divider) (R : ℝ → Chart → Wave.Fixer)
      (p : (n : ℝ) → Chart → ℕ → Palette (Slot n) Note),
    (∀ n, (op n).Operational) ∧
    (∀ n c, c.Works → Wave.Private c (R n c)) ∧
    ∀ n c P, Tape.engine n c P = Kino.engine n c (op n) (p n c P) Tape.δ (R n c)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Studio
