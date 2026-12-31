module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Scaling

`rescale D`: pull back by the plane dilation `(u,y) ↦ (Du,y/D)`
and divide each field by D to its scaling power. Corresponds
(D positive) to measuring physical lengths in units D; see Scale
for the naturality statements.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN

set_option autoImplicit false

@[expose] public section
noncomputable section

def zoomPlane (D : ℝ) (p : Plane) : Plane := (D * p.1, p.2 / D)

def zoomShell (D : ℝ) (x : Shell) : Shell := (zoomPlane D x.1, x.2)

def rescale (D : ℝ) (v : Field) : Field :=
  fun x => scale D (v (zoomShell D x))

theorem zoomPlane_mul (D d : ℝ) (p : Plane) :
    zoomPlane D (zoomPlane d p) = zoomPlane (D*d) p := by
  refine Prod.ext ?_ ?_
  · exact (mul_assoc _ _ _).symm
  · simp only [zoomPlane, div_eq_mul_inv, mul_inv_rev, mul_assoc]

@[simp]
theorem zoomPlane_one (p : Plane) : zoomPlane 1 p = p := by simp [zoomPlane]

theorem zoomShell_mul (D d : ℝ) (x : Shell) :
    zoomShell D (zoomShell d x) = zoomShell (D*d) x :=
  Prod.ext (zoomPlane_mul ..) rfl

@[simp]
theorem zoomShell_one (x : Shell) : zoomShell 1 x = x := Prod.ext (zoomPlane_one _) rfl

theorem scale_mul (D d : ℝ) (s : State) :
    scale D (scale d s) = scale (D*d) s := by
  simp only [scale, mul_zpow, mul_assoc]

@[simp] theorem scale_one (s : State) : scale 1 s = s := by simp [scale]

theorem rescale_mul (D d : ℝ) (v : Field) :
    rescale D (rescale d v) = rescale (D*d) v := by
  funext x
  simp only [rescale, scale_mul, zoomShell_mul, mul_comm d D]

@[simp]
theorem rescale_one (v : Field) : rescale 1 v = v := by
  funext x
  simp only [rescale, scale_one, zoomShell_one]

def scaleL (D : ℝ) : State →L[ℝ] State :=
  LinearMap.toContinuousLinearMap {
    toFun := scale D
    map_add' := by
      intro s t
      exact Prod.ext (funext fun _ => mul_add ..) (funext fun _ => mul_add ..)
    map_smul' := by
      intro r s
      exact Prod.ext (funext fun _ => mul_left_comm ..) (funext fun _ => mul_left_comm ..)
  }

@[simp]
theorem scaleL_apply (D : ℝ) (s : State) : scaleL D s = scale D s := rfl

def zoomShellL (D : ℝ) : Shell →L[ℝ] Shell :=
  LinearMap.toContinuousLinearMap {
    toFun := zoomShell D
    map_add' := by
      intro x y
      refine Prod.ext (Prod.ext ?_ ?_) rfl
      · exact mul_add ..
      · exact add_div ..
    map_smul' := by
      intro r x
      refine Prod.ext (Prod.ext ?_ ?_) rfl
      · exact mul_left_comm ..
      · exact mul_div_assoc ..
  }

@[simp]
theorem zoomShellL_apply (D : ℝ) (x : Shell) : zoomShellL D x = zoomShell D x := rfl

theorem cAt_rescale {k : ℕ∞} {v : Field} {D : ℝ} {x : Shell}
    (hv : CAt k v (zoomShell D x)) : CAt k (rescale D v) x :=
  (scaleL D).contDiff.contDiffAt.comp x (hv.comp x (zoomShellL D).contDiff.contDiffAt)

variable (c : ℝ) (s : State)

theorem f_scale : f (scale c s) = f s := by simp [f, F, scale, iz.p]

theorem b_scale (j) : b (scale c s) j = c * b s j := by simp [b, scale, iz.p]

theorem E_scale (i j) : E (scale c s) i j = E s i j := by simp [E, scale, iz.p]

theorem det_scale : det (scale c s) = det s := by simp [det, E_scale]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN
