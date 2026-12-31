module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Base

/-!
# Linearity in radiation coordinates

These formulas do not require regularity; the zoom field integral is defined
so as to be linear even where a corresponding integral estimate or analytic
property would only be available with hypotheses.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Zoom] (r : KS3)

theorem polar_add (x y : Rad) :
    polar r (x + y) = polar r x + polar r y :=
  funext fun _ => smul_add _ _ _

theorem polar_smul (c : KC) (x : Rad) :
    polar r (c • x) = c • polar r x := by
  funext p
  simp only [polar, Pi.smul_apply]
  exact smul_comm _ _ _

theorem unpolar_add (g h : Film) :
    unpolar r (g+h) = unpolar r g + unpolar r h := by
  funext z
  rw [Pi.add_apply]
  unfold unpolar
  split
  · rw [zero_add]
  · rw [← smul_add]
    exact congrArg (_ • ·) (funext fun _ => mul_add _ _ _)

theorem unpolar_smul (c : KC) (g : Film) :
    unpolar r (c • g) = c • unpolar r g := by
  funext z
  rw [Pi.smul_apply]
  unfold unpolar
  split
  · rw [smul_zero]
  · rw [smul_comm c]
    exact congrArg (_ • ·) (funext fun _ => mul_left_comm _ _ _)

private theorem vol_smul (c : KC) (f : K → Hel) :
    ∫ᶻ x, c • f x = c • ∫ᶻ x, f x :=
  (map_integralZ volumeZ f ((LinearMap.lsmul KC Hel c).restrictScalars K)).symm

theorem radiation_add (x y : Rad) :
    radiation r (x+y) = radiation r x + radiation r y := by
  funext p
  simp only [radiation, polar_add, Pi.add_apply, smul_add, integralZ_add]

theorem radiation_smul (c : KC) (x : Rad) :
    radiation r (c • x) = c • radiation r x := by
  funext p
  rw [Pi.smul_apply, radiation, radiation, smul_comm c, ← vol_smul]
  rw [polar_smul]
  simp only [Pi.smul_apply]
  exact congrArg (_ • ·) (integralZ_congr (fun _ _ => smul_comm _ _ _))

theorem unradiation_add (g h : Film) :
    unradiation r (g+h) = unradiation r g + unradiation r h := by
  unfold unradiation
  rw [← unpolar_add]
  congr 1
  funext p
  simp only [Pi.add_apply, smul_add, integralZ_add]

theorem unradiation_smul (c : KC) (g : Film) :
    unradiation r (c • g) = c • unradiation r g := by
  unfold unradiation
  rw [← unpolar_smul]
  congr 1
  funext p
  rw [Pi.smul_apply, smul_comm c, ← vol_smul]
  simp only [Pi.smul_apply]
  exact congrArg (_ • ·) (integralZ_congr (fun _ _ => smul_comm _ _ _))

def polarLinear : Rad →ₗ[KC] Film where
  toFun := polar r
  map_add' := polar_add r
  map_smul' := polar_smul r

@[simp] theorem polar_zero : polar r 0 = 0 :=
  (polarLinear r).map_zero

def unpolarLinear : Film →ₗ[KC] Rad where
  toFun := unpolar r
  map_add' := unpolar_add r
  map_smul' := unpolar_smul r

@[simp] theorem unpolar_zero : unpolar r 0 = 0 :=
  (unpolarLinear r).map_zero

def radiationLinear : Rad →ₗ[KC] Film where
  toFun := radiation r
  map_add' := radiation_add r
  map_smul' := radiation_smul r

@[simp] theorem radiation_zero : radiation r 0 = 0 :=
  (radiationLinear r).map_zero

def unradiationLinear : Film →ₗ[KC] Rad where
  toFun := unradiation r
  map_add' := unradiation_add r
  map_smul' := unradiation_smul r

@[simp] theorem unradiation_zero : unradiation r 0 = 0 :=
  (unradiationLinear r).map_zero

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack
