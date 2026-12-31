module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Sheet
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcAxes

/-! # Normalized differentiation in phase space
Directions for the sheet derivatives `nx` and `nk`. Used in matching
global to local calculus, and in the Hamilton vector field calculation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Normalized

set_option autoImplicit false

@[expose] public section
noncomputable section

def n (x : X 4) (i : Fin 4) := x i / len x

def dx (z : Loc) (i : Fin 4) : Loc :=
  (len z.1 • axis _ i, n z.1 i • z.2)
def dk (i : Fin 4) : Loc := (0, axis _ i)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Loc → E) (z : Loc)

lemma nk_eq (i) : nk i f z = fderiv ℝ f z (dk i) := rfl

lemma sum_axes (x : X 4) : ∑ i, x i • axis (X 4) i = x :=
  Axes.expansion x

lemma nx_eq (i) : nx i f z = fderiv ℝ f z (dx z i) := by
  have a : dx z i = len z.1 • axis Loc (.inl i) + n z.1 i • ∑ j, z.2 j • dk j := by
    change _ = _ • (axis (X 4) i, (0 : X 4)) + _
    apply Prod.ext <;> simp [dx, dk, Prod.fst_sum, Prod.snd_sum, sum_axes]
  rw [a, map_add, map_smul, map_smul, map_sum]
  simp_rw [map_smul]
  rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Normalized
