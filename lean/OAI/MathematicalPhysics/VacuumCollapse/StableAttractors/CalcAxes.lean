module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic

/-!
# Coordinate representation
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable {E F ι κ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes F κ]

namespace Axes

@[simp]
theorem coord_axis [DecidableEq ι] (i j : ι) :
    coord i (axis E j) = if i = j then 1 else 0 := by
  split
  · subst j; exact self i
  · exact ne ‹_›

variable [Fintype ι]

theorem expansion (x : E) :
    ∑ i : ι, coord i x • axis E i = x := by
  classical
  apply Axes.ext
  intro i
  simp

variable (E) in
/-- Pass to coordinate space via the axes. -/
def repr : E ≃L[ℝ] (ι → ℝ) where
  toFun x i := coord i x
  invFun v := ∑ i : ι, v i • axis E i
  left_inv := expansion
  right_inv v := by
    classical
    ext i
    simp
  map_add' x y := funext fun _ => map_add _ _ _
  map_smul' r x := funext fun _ => map_smul _ _ _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem repr_apply (x : E) (i : ι) : repr E x i = coord i x := rfl

theorem repr_symm (v : ι → ℝ) : (repr E).symm v = ∑ i, v i • axis E i := rfl

end Axes

@[simp] theorem axis_real (i : Unit) : axis ℝ i = 1 := rfl
@[simp] theorem Axes.coord_real (i : Unit) (x : ℝ) : coord i x = x := rfl

theorem axis_pi [Fintype ι] [DecidableEq ι] (i : ι) :
    axis (ι → ℝ) i = Pi.single i 1 := rfl

@[simp] theorem axis_apply [Fintype ι] [DecidableEq ι] (i j : ι) :
    axis (ι → ℝ) i j = if j = i then 1 else 0 :=
  Axes.coord_axis (E := ι → ℝ) j i

@[simp] theorem Axes.coord_pi [Fintype ι] [DecidableEq ι] (i : ι) (x : ι → ℝ) :
    coord i x = x i := rfl

@[simp] theorem axis_inl (i : ι) : axis (E × F) (Sum.inl i) = (axis E i, 0) := rfl
@[simp] theorem axis_inr (i : κ) : axis (E × F) (Sum.inr i) = (0, axis F i) := rfl

@[simp] theorem Axes.coord_inl (i : ι) (x : E × F) :
    coord (Sum.inl i) x = coord i x.1 := rfl

@[simp] theorem Axes.coord_inr (i : κ) (x : E × F) :
    coord (Sum.inr i) x = coord i x.2 := rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
