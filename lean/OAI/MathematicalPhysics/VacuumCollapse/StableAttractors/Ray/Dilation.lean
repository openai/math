module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Def
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEquivariance

-- internal

/-!
# Dilation as a linear map
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray

set_option autoImplicit false

open scoped Accelerate FastAdditive
open Filter

variable {n : ℕ}

/-- The linear map dilating momentum. -/
def dilL (k : ℝ) : Phase n →L[ℝ] Phase n :=
  (ContinuousLinearMap.fst ℝ _ _).prod (k • ContinuousLinearMap.snd ℝ _ _)

lemma dilL_apply (k : ℝ) (v : Phase n) : dilL k v = dil k v := /-impl-/ by rfl

/-- For nonzero factor, dilation is a linear equivalence. -/
def dilEquiv {a : ℝ} (ha : a ≠ 0) : Phase n ≃L[ℝ] Phase n :=
  .prodCongr (.refl ℝ _) (.smulLeft (Units.mk0 a ha))

lemma fderiv_dir_dil {a : ℝ} (ha : 0 < a) (z v : Phase n) :
    fderiv ℝ dir (dil a z) (dil a v) = fderiv ℝ dir z v := /-impl-/
  fderiv_intertwines (x := z) (f := dir) (g := dir)
    (dilEquiv ha.ne') (.refl ℝ _) (Eventually.of_forall (dir_dil ha)) v

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray
