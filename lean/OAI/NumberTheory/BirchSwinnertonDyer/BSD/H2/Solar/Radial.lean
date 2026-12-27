module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Solar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Maps

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open BSD.CAT

variable {X : Type*} [Lattice X] [Shifted X] [MetricSpace X] [Zero X] [Loose X]
variable {Y : Type*} [Lattice Y] [Shifted Y] [MetricSpace Y] [Zero Y] [Loose Y]

namespace Solar

variable (R : Solar X Y)

def ofRadial [Tight X] (f : X → Y) (mono : Monotone f)
    (shift' : ∀ (t : ℝ) x, f (shift t x) = shift t (f x))
    (norm : ∀ x, dist 0 (f x) = dist 0 x) :
    Solar X Y where
  toFun := f
  monotone' := mono
  shift' := shift'
  norm' := norm
  dist_le' := by
    apply dist_le_of_radial f mono shift' 0
    intro x
    rw [show f 0 = 0 from (dist_eq_zero.mp (by simp [norm] : dist 0 (f 0) = 0)).symm,norm]

@[simp] theorem ofRadial_apply [Tight X] {f : X → Y} {h₁ h₂ h₃} (x : X) :
    (ofRadial f h₁ h₂ h₃) x = f x := by rfl

theorem map_sort {x y : X} (h : Near x y)
    (hp : dist (R x) (R y) = dist x y) :
    R (x ⊓ y) = R x ⊓ R y ∧ R (x ⊔ y) = R x ⊔ R y :=
  map_sort_of_dist R R.monotone R.dist_le (R.map_near h) hp

theorem map_sort_zero {x : X} (h : Near 0 x) :
    R (x ⊓ 0) = R x ⊓ 0 ∧ R (x ⊔ 0) = R x ⊔ 0 := by
  simpa using R.map_sort h.symm (by simp)

variable [Tight X]

@[simp] theorem map_inf_zero (x : X) : R (x ⊓ 0) = R x ⊓ 0 :=
  (R.map_sort_zero (near _ _)).1
@[simp] theorem map_sup_zero (x : X) : R (x ⊔ 0) = R x ⊔ 0 :=
  (R.map_sort_zero (near _ _)).2

@[simp] theorem map_inf_const (x : X) (t : ℝ) :
    R (x ⊓ shift t 0) = R x ⊓ shift t 0 := by
  rw [← show shift t (shift (-t) x) = x by simp, ← shift_inf, map_shift,
      map_inf_zero, shift_inf, map_shift]
  simp

@[simp] theorem map_sup_const (x : X) (t : ℝ) :
    R (x ⊔ shift t 0) = R x ⊔ shift t 0 := by
  rw [← show shift t (shift (-t) x) = x by simp, ← shift_sup, map_shift,
      map_sup_zero, shift_sup, map_shift]
  simp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Solar
