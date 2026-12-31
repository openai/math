module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRPatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCritter

/-!
# Scaling into the early slab
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab

set_option autoImplicit false

@[expose] public section
noncomputable section

/-- Multiply physical lengths by (positive) s. -/
def scale (s : ℝ) (E : EarlySlab) : EarlySlab :=
  ⟨s ^ 2 • E.pair, E.horizon⟩

/-- Take the two-cylinder launch data, scaled by s after restoring the
physical length factor. -/
def ofLaunch (l : Cyl.Launch) (s : ℝ) : EarlySlab :=
  scale s ⟨l.phys, l.H⟩

/-- Scaled model. -/
def ofModel (m : Cyl.Model) (s : ℝ) : EarlySlab :=
  scale s ⟨m.phys, m.H⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EarlySlab
