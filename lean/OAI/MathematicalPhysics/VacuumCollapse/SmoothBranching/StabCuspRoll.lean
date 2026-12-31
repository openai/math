module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.StabCuspPush
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.FrameRates

/-!
# Comoving variables

Spatial dilation from comoving to aligned coordinates, about a fixed
reference time (the origin of the scale). After change of variables,
multiply a wave operator by the longitudinal dilation. Also specify
the indicial principal part of this new operator: what remains to
order one under the alignment conditions as scale goes to zero.
See Hc4 and V.F2.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
@[expose] public section
noncomputable section

open WJ
open scoped ContDiff Matrix FastInstances

namespace Frame.Rates
open SmoothBranching.Extensions

def d (r : Rates) (p t : ℝ) : ℝ := r.dil (t - p) 0

def roll (r : Rates) (p : ℝ) (x : V 4) : V 4 :=
  tx (x 0) (r.dil (x 0 - p) * sp x)

def unroll (r : Rates) (p : ℝ) := ((-r) : Rates).roll p

/-- Multiply the wave operator *after* change of variables. -/
def zLC {I K : Type*} [Ring K] [Algebra ℝ K] [DecidableEq I]
    (r : Rates) (p : ℝ) (l : V 4 → LC I K) (x : V 4) : LC I K :=
  let y := r.roll p x
  r.d p (x 0) • (l y).push (j2 (r.unroll p) y)

variable (r : Rates) (p : ℝ)

def drift4 : V 4 := tx 0 r.speed

def dil4 (t : ℝ) : V 4 := fun i => Real.exp (t * r.drift4 i)

@[simp] theorem drift4_zero : r.drift4 0 = 0 := rfl
@[simp] theorem drift4_succ (i : Fin 3) : r.drift4 i.succ = r.speed i := rfl
@[simp] theorem dil4_zero (t) : r.dil4 t 0 = 1 := by simp [dil4]
@[simp] theorem dil4_succ (t) (i : Fin 3) : r.dil4 t i.succ = r.dil t i := rfl

theorem d_eq (t) : r.d p t = Real.exp ((t-p)*r.κ) := rfl
theorem d_pos (t) : 0 < r.d p t := Real.exp_pos _

@[simp] theorem roll_time (x) : r.roll p x 0 = x 0 := rfl
@[simp] theorem unroll_time (x) : r.unroll p x 0 = x 0 := rfl

theorem roll_apply (x i) : r.roll p x i = r.dil4 (x 0 - p) i * x i := by
  refine Fin.cases ?_ (fun _ => rfl) i
  simp

theorem drift4_neg : drift4 (-r) = -r.drift4 := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · refine Fin.cases ?_ (fun _ => rfl) j
    rfl

theorem unroll_apply (x i) : r.unroll p x i = r.dil4 (p - x 0) i * x i := by
  rw [unroll, roll_apply]
  simp [dil4, drift4_neg, sub_mul]

@[simp] theorem unroll_roll (x) : r.unroll p (r.roll p x) = x := by
  funext i
  rw [unroll_apply, roll_time, roll_apply, ← mul_assoc]
  simp [dil4, ← Real.exp_add, ← add_mul]

@[simp] theorem roll_unroll (x) : r.roll p (r.unroll p x) = x := by
  funext i
  rw [roll_apply, unroll_time, unroll_apply, ← mul_assoc]
  simp [dil4, ← Real.exp_add, ← add_mul]

variable {k : ℕ∞ω}

theorem contDiff_d : ContDiff ℝ k (r.d p) :=
  ((contDiff_id.sub contDiff_const).mul contDiff_const).exp

theorem contDiff_roll : ContDiff ℝ k (r.roll p) := by
  rw [contDiff_pi]
  intro i
  simp_rw [roll_apply]
  exact ((((contDiff_apply ℝ ℝ 0).sub contDiff_const).mul contDiff_const).exp).mul (contDiff_apply ℝ ℝ i)

theorem contDiff_unroll : ContDiff ℝ k (r.unroll p) :=
  contDiff_roll _ _

local notation "δ" i:max j:max => (ite ((i : Fin 4) = j) (1:ℝ) 0)

private theorem ddil (x : V 4) (i) :
    DifferentiableAt ℝ (fun y => r.dil4 (y 0 - p) i) x := by
  unfold dil4
  fun_prop

private theorem pd_dil (x : V 4) (i j) :
    pd j (fun y => r.dil4 (y 0 - p) i) x = δ 0 j * r.drift4 i * r.dil4 (x 0 - p) i := by
  unfold pd dil4
  rw [fderiv_exp (by fun_prop), smul_apply]
  change _ * pd j (fun y => (y 0 - p)*r.drift4 i) x = _
  rw [pd_fun_mul (by fun_prop) (differentiableAt_const _), pd_sub_const, pd_proj, pd_const]
  ring

theorem pd_roll (x i j) :
    pd j (r.roll p) x i =
      δ 0 j * r.drift4 i * r.roll p x i + δ i j * r.dil4 (x 0 - p) i := by
  rw [← pd_apply ((contDiff_roll r p).differentiable one_ne_zero x)]
  simp_rw [roll_apply]
  rw [pd_fun_mul (ddil ..) (by fun_prop), pd_dil, pd_proj]
  ring

theorem pd_pd_roll (x i j k) :
    pd k (pd j (r.roll p)) x i =
      δ 0 j * r.drift4 i * pd k (r.roll p) x i +
      δ i j * (δ 0 k * r.drift4 i * r.dil4 (x 0 - p) i) := by
  have h := ((contDiff_roll r p).pd j le_rfl).differentiable one_ne_zero x
  have d := (contDiff_roll r p).differentiable one_ne_zero x
  have dr : DifferentiableAt ℝ (fun y => r.roll p y i) x :=
    (differentiableAt_pi.mp d) i
  rw [← pd_apply h]
  simp_rw [pd_roll _ _ _ _ j]
  rw [pd_fun_add (dr.const_mul _) ((ddil ..).const_mul _), pd_const_mul, pd_const_mul, pd_dil, pd_apply d]

theorem pd_unroll (x i j) :
    pd j (r.unroll p) x i =
      δ 0 j * (-r.drift4 i) * r.unroll p x i + δ i j * dil4 (-r) (x 0 - p) i := by
  rw [unroll, pd_roll, drift4_neg, Pi.neg_apply]

theorem pd_pd_unroll (x i j k) :
    pd k (pd j (r.unroll p)) x i =
      δ 0 j * (-r.drift4 i) * pd k (r.unroll p) x i +
      δ i j * (δ 0 k * (-r.drift4 i) * dil4 (-r) (x 0 - p) i) := by
  rw [unroll, pd_pd_roll, drift4_neg, Pi.neg_apply]

end Frame.Rates

namespace WJ.LC

open SmoothBranching.Frame
variable {I K : Type*}

/-- Mixed principal coefficient. -/
def w (l : LC I K) : ℝ := l.a 0 1

variable [Ring K] [Algebra ℝ K] [DecidableEq I]

def leading (r : Rates) (l : LC I K) : LC I K :=
  (Matrix.single 0 1 l.w + Matrix.single 1 0 l.w,
    Pi.single 1 (l.b 1 - (2 * r.κ * l.w) • 1), 0)

/-- Leading displacement generator. Indeed the leading wave operator is
`-2 w (∂t − redR) ∂v` on fields when `w ≠ 0`. -/
def redR (l : LC I K) (r : Rates) : Matrix I I K :=
  r.κ • 1 - (2 * l.w)⁻¹ • l.b 1

end WJ.LC

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
