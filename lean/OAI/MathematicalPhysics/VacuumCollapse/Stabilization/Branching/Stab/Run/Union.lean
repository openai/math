module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Across
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cipher
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Canon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground.StabRegDefs
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Run

/-!
# Expanding-side station condition

Channel compatibility, and admissibility of the extension and solution in
chamber E (Ha4, Hc).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open SmoothBranching

open scoped ENat SmoothBranching.FastInstances

structure Union {θ : Turf} (s : Run θ) (k : ℕ∞) (j : ℕ) : Prop where
  cipher : Ha.Cipher s.setup s.east k s.P
  studio : Ha.StudioE s.east s.xi s.cap s.v k s.P
  pairing : Ha.Pairing s.east s.xi s.cap s.u s.v
  period : Function.Periodic s.v s.P
  canon (t : ℝ) : Ha.canonE s.cap (s.v t) = s.v t
  iso : (Ground.Iso j Set.univ).mem s.v
  per : s.v.Per Set.univ

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Run
