module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManConformalDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Notation in the far strip

We use logarithmic evolutionary time `s`, with
`Y = exp(-2s)`. Thus `η = exp(-s/8)` is the sixteenth root of `Y`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far

set_option autoImplicit false

@[expose] public section
noncomputable section

open Extensions

open _root_.Set _root_.Filter Topology
open scoped Matrix Matrix.Norms.Elementwise

def Y2s (Y : ℝ) : ℝ := -Real.log Y / 2
def s2Y (s : ℝ) : ℝ := Real.exp (-2 * s)

def fromLog (p : V 4) : V 4 := tx (s2Y (p 0)) (sp p)
def toLog (z : V 4) : V 4 := tx (Y2s (z 0)) (sp z)

def η (Y : ℝ) : ℝ := Real.exp (-Y2s Y / 8)

/-- `false`: ordinary wide end; `true`: strong end. -/
def rate (d : Bool) : ℝ := if d then 3 else 1
def wt (d : Bool) (t : ℝ) : ℝ := Real.exp (rate d * t / 2)

/-- Conormal jet seminorm. -/
def cnorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (u : V 4 → E) (z : V 4) : ℝ :=
  jnorm k (u ∘ fromLog) (toLog z)

def yLoc (z : V 4) : ℝ := Real.exp (z 1) * z 0
def physLoc (K : V 4 → Mat 4 4) (z : V 4) := (yLoc z)⁻¹ ^ 2 • K z

variable {k : WithTop ℕ∞} {Y : ℝ} {z : V 4}

theorem Y2s_s2Y (s : ℝ) : Y2s (s2Y s) = s := by
  rw [Y2s, s2Y, Real.log_exp]; ring

theorem s2Y_Y2s (h : 0 < Y) : s2Y (Y2s Y) = Y := by
  unfold s2Y Y2s
  convert Real.exp_log h using 2
  ring

theorem s2Y_pos (s : ℝ) : 0 < s2Y s := Real.exp_pos _

theorem η_pos (Y : ℝ) : 0 < η Y := Real.exp_pos _

theorem η_pow (h : 0 < Y) : η Y ^ 16 = Y := by
  rw [η, ← Real.exp_nat_mul]
  convert s2Y_Y2s h using 1
  unfold s2Y
  congr 1
  ring

theorem η_pow_eight (h : 0 < Y) : η Y ^ 8 = √Y :=
  (Real.sqrt_sq (pow_nonneg (η_pos Y).le 8)).symm.trans
    (by rw [← pow_mul, show 8 * 2 = 16 from rfl, η_pow h])

theorem rate_ge (d : Bool) : 1 ≤ rate d := by cases d <;> norm_num [rate]

theorem wt_pos (d : Bool) (r : ℝ) : 0 < wt d r := Real.exp_pos _

theorem wt_mono (d : Bool) : Monotone (wt d) := fun _ _ h =>
  Real.exp_le_exp.mpr <| div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (zero_le_one.trans (rate_ge _))) (by norm_num)

theorem fromLog_zero (p : V 4) : fromLog p 0 = s2Y (p 0) := rfl
theorem fromLog_one (p : V 4) : fromLog p 1 = p 1 := rfl
theorem sp_fromLog (p : V 4) : sp (fromLog p) = sp p := sp_tx ..

theorem toLog_zero (z : V 4) : toLog z 0 = Y2s (z 0) := rfl
theorem toLog_one (z : V 4) : toLog z 1 = z 1 := rfl
theorem sp_toLog (z : V 4) : sp (toLog z) = sp z := sp_tx ..

theorem fromLog_pos (p : V 4) : 0 < fromLog p 0 := s2Y_pos _

theorem fromLog_toLog (h : 0 < z 0) : fromLog (toLog z) = z := by
  rw [fromLog, toLog_zero, s2Y_Y2s h, sp_toLog, tx_sp]

theorem toLog_fromLog (p : V 4) : toLog (fromLog p) = p := by
  rw [toLog, fromLog_zero, Y2s_s2Y, sp_fromLog, tx_sp]

theorem contDiffAt_Y2s (h : 0 < Y) : ContDiffAt ℝ k Y2s Y :=
  (contDiffAt_id.log h.ne').neg.div_const 2

theorem contDiffAt_η (h : 0 < Y) : ContDiffAt ℝ k η Y :=
  ((contDiffAt_Y2s h).neg.div_const 8).exp

theorem contDiff_s2Y : ContDiff ℝ k s2Y := (contDiff_const.mul contDiff_id).exp

theorem contDiff_fromLog : ContDiff ℝ k fromLog :=
  (contDiff_s2Y.comp (contDiff_apply ..)).tx contDiff_sp

theorem contDiffAt_toLog (h : 0 < z 0) : ContDiffAt ℝ k toLog z :=
  ((contDiffAt_Y2s h).comp z (contDiff_apply ..).contDiffAt).tx contDiff_sp.contDiffAt

theorem contDiff_wt (d : Bool) : ContDiff ℝ k (wt d) :=
  ((contDiff_const.mul contDiff_id).div_const 2).exp

theorem contDiff_yLoc : ContDiff ℝ k yLoc :=
  (contDiff_apply ..).exp.mul (contDiff_apply ..)

theorem yLoc_pos (h : 0 < z 0) : 0 < yLoc z := mul_pos (Real.exp_pos _) h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : V 4 → E} {i j : ℕ}

theorem cnorm_fromLog (i : ℕ) (u : V 4 → E) (p : V 4) :
    cnorm i u (fromLog p) = jnorm i (u ∘ fromLog) p := by rw [cnorm, toLog_fromLog]

theorem cnorm_mono (h : i ≤ j) : cnorm i u z ≤ cnorm j u z := jnorm_mono h

theorem cnorm_zero (hz : 0 < z 0) : cnorm 0 u z = ‖u z‖ := by
  rw [cnorm, jnorm_zero, Function.comp_apply, fromLog_toLog hz]

theorem norm_le_cnorm (i : ℕ) (u : V 4 → E) (hz : 0 < z 0) : ‖u z‖ ≤ cnorm i u z :=
  (cnorm_zero hz).symm.le.trans (cnorm_mono (Nat.zero_le _))

theorem cnorm_congr (hz : 0 < z 0) (h : u =ᶠ[𝓝 z] v) :
    cnorm i u z = cnorm i v z :=
  jnorm_congr (h.comp_tendsto (by
    simpa only [ContinuousAt, fromLog_toLog hz] using
      (contDiff_fromLog (k := 0)).continuous.continuousAt (x := toLog z)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far
