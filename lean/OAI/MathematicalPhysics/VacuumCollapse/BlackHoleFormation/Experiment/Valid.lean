module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Experiment.Experiment
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Solution.PhysicalValid
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Source

/-!
# Formation and concealment: within one experiment
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Experiment

set_option autoImplicit false

@[expose] public section
open SmoothBranching
open Set
open scoped ContDiff

/-- The phases of the experiment, on an interval of pulse strength times a disk.
(In the theorem this experiment takes place for every small fixed background `s`.) -/
structure Valid (e : Experiment) (j : ℕ) (l : ℝ) (D : Set (V 3))
    (f : ℝ × V 3 → News) : Prop where
  order : ∀ y ∈ D, l < e.B y ∧ e.B y < e.C y ∧ e.C y < 1
  solutions : ∀ z ∈ Ioo l 1 ×ˢ D, (e.sol z).Valid j (f z) z.1 (e.B z.2) (e.C z.2)
  easy : ∀ y ∈ D, ∃ a > e.B y, ∀ b ∈ Ioo l 1, b < a → (e.sol (b, y)).Easy
  common : ∃ X : Source, ∀ z ∈ Ioo l 1 ×ˢ D, X.Embeds (e.sol z) ∞

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Experiment
