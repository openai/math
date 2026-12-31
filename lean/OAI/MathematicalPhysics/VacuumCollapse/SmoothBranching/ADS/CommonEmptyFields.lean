module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereArea

/-!
# Cylinder analysis conventions

Round area, cylinder volume on one fundamental period, and frame
derivatives. Fields with values in fixed normed spaces; typically
frame components in the canonical frame (`ESU.frame`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Real

abbrev area2 : Measure S2 := sph.area 2
abbrev area3 : Measure S3 := sph.area 3
abbrev prob2 : Measure S2 := sph.prob 2
abbrev prob3 : Measure S3 := sph.prob 3
abbrev volESU : Measure ESU := (volume (α := ℝ)).prod area3

/-- Cylinder volume over one period; all space (both halves). -/
def volPeriod : Measure ESU := (volume.restrict (Ioc 0 (2 * π))).prod area3

instance : IsFiniteMeasure volPeriod := by
  unfold volPeriod
  infer_instance

lemma volPeriod_eq :
    volPeriod = volESU.restrict ((Ioc 0 (2 * π)) ×ˢ univ) := by
  rw [volESU, ← Measure.prod_restrict, Measure.restrict_univ]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differentiate in column `i` of the given frame. -/
def frD {n m : ℕ} (M : Mfd n) (fr : M → Mat n m) (i : Fin m) (f : M → E) (x : M) : E :=
  mderiv M f x ((fr x).col i)

/-- Iterated frame differentiation (outermost first). -/
def frDs {n m : ℕ} (M : Mfd n) (fr : M → Mat n m) (is : List (Fin m)) (f : M → E) : M → E :=
  is.foldr (frD M fr) f

abbrev Qderiv (i : Fin 3) (f : S3 → E) : S3 → E := frD S3 S3.frame i f
abbrev Qderivs (is : List (Fin 3)) (f : S3 → E) : S3 → E :=
  frDs S3 S3.frame is f

@[simp]
lemma Qderivs_nil (f : S3 → E) : Qderivs [] f = f := rfl

lemma Qderivs_cons (i : Fin 3) (is : List (Fin 3)) (f : S3 → E) :
    Qderivs (i :: is) f = Qderiv i (Qderivs is f) := rfl

abbrev Ederiv (i : Fin 4) (f : ESU → E) : ESU → E := frD ESU ESU.frame i f
abbrev Ederivs (is : List (Fin 4)) (f : ESU → E) : ESU → E :=
  frDs ESU ESU.frame is f

@[simp]
lemma Ederivs_nil (f : ESU → E) : Ederivs [] f = f := rfl

lemma Ederivs_cons (i : Fin 4) (is : List (Fin 4)) (f : ESU → E) :
    Ederivs (i :: is) f = Ederiv i (Ederivs is f) := rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
