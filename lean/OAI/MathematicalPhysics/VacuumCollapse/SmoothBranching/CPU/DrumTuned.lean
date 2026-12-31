module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Eq
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.Roll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationScope

/-!
# Clean coefficients and their variations

Clean means using the periodic solution on an exact station (ticket).
Files such as this need no calendar.

We work in absolute time (even on periodic fields); besides the
clean fields we will need their variations by nonperiodic offsets.
We use the modified equation, including scale feedback (Ca2); its
bias is calibrated for the ticket, so its residual on the ticket
doesn't change.

`linT` is a wave operator with **no** delay: we don't vary the
feedback here. But the variation `dlinT` of the coefficients of
that operator does include feedback variation!
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open EAlg WJ Stab Ha
open scoped Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable [Bench] [Scope] (tk : Station)

def uT : Fld := (Scope.u tk).uncurry

def rollT : Roll := (Scope.scene tk).setup.roll (Scope.P tk)

/-- Bias for each long period. -/
def biasT : ℤ → ℝ := (rollT tk).listen (Scope.u tk)

def sceneT : Scene :=
  (rollT tk).scene (Scope.scene tk).setup (biasT tk)

def envT : V 4 → Ambient :=
  ((sceneT tk).env (Scope.u tk)).uncurry

def stateT : V 4 → State :=
  fun x ↦ (envT tk x, j2 (uT tk) x)

def accelT : Fld :=
  fun x ↦ Reduced.form.resid (stateT tk x)

def linT : V 4 → LC SymIx ℝ :=
  fun x ↦ Reduced.form.lin (stateT tk x)

variable (m : Fld)

def denvT : V 4 → Ambient :=
  ((sceneT tk).denv (Scope.u tk) (Ground.curry m)).uncurry

def dstateT : V 4 → State :=
  fun x ↦ (denvT tk m x, j2 m x)

def daccelT : Fld :=
  fun x ↦ fderiv ℝ Reduced.form.resid (stateT tk x) (dstateT tk m x)

def dlinT : V 4 → LC SymIx ℝ :=
  fun x ↦ fderiv ℝ Reduced.form.lin (stateT tk x) (dstateT tk m x)

lemma stateT_scene : stateT tk = ((sceneT tk).state (Scope.u tk)).uncurry := by
  unfold stateT uT
  rw [← Ground.uncurry_j2]
  rfl

lemma accelT_scene : accelT tk = ((sceneT tk).F (Scope.u tk)).uncurry := by
  unfold accelT
  rw [stateT_scene]
  rfl

lemma linT_scene : linT tk = ((sceneT tk).lc (Scope.u tk)).uncurry := by
  unfold linT
  rw [stateT_scene]
  rfl

lemma daccelT_scene :
    daccelT tk m = ((sceneT tk).dF (Scope.u tk) (Ground.curry m)).uncurry := by
  have h : j2 m = (Ground.curry m).j2.uncurry := by simp
  unfold daccelT dstateT
  rw [stateT_scene, h]
  rfl

/-! ## Total linear extensions

On proper tickets all sensors are within radius 0.121.
Requiring regularity at the output event and at potential sensors
within one span back or forward is enough.
-/

def Touche (x : V 4) : Prop :=
  ContDiffAt ℝ 2 m x ∧
  ∀ y : V 4, rad (sp y) ≤ 0.121 → |y 0 - x 0| ≤ (sceneT tk).setup.span → ContDiffAt ℝ 1 m y

/-- Linear extension of the direction response. Only used when the
`Touche`-restricted equation admits such extension. -/
def dstateExtT : Fld →ₗ[ℝ] V 4 → State :=
  LinearMap.pi fun x ↦ Classical.epsilon fun L : Fld →ₗ[ℝ] State ↦
    ∀ m, Touche tk m x → L m = dstateT tk m x

def dlinExtT : Fld →ₗ[ℝ] V 4 → LC SymIx ℝ :=
  LinearMap.pi fun x ↦ (fderiv ℝ Reduced.form.lin (stateT tk x)).toLinearMap.comp <|
    (LinearMap.proj x).comp (dstateExtT tk)

def daccelExtT : Fld →ₗ[ℝ] Fld :=
  LinearMap.pi fun x ↦ (fderiv ℝ Reduced.form.resid (stateT tk x)).toLinearMap.comp <|
    (LinearMap.proj x).comp (dstateExtT tk)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU
