module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Tempo
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Gas propagator group

The transport equation with generator a scalar plus a multiple of one fixed
operator uses a two-parameter exponential. In particular this works in
complex-analytic families. See PRS I.C on transverse and tail packets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Turn

set_option autoImplicit false

public section
noncomputable section

open NormedSpace
open scoped FastInstances FastInstances.Normed Tempo ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Ω : E →L[ℂ] E)

/-- The group exp(a I + b Ω). -/
def gear (a b : ℂ) : E →L[ℂ] E :=
  exp (a • 1 + b • Ω)

lemma gear_zero : gear Ω 0 0 = 1 := by rw [gear, zero_smul, zero_smul, add_zero, exp_zero]

private lemma commute_gen (a b : ℂ) : Commute Ω (a • 1 + b • Ω) :=
  ((Commute.one_right _).smul_right a).add_right ((Commute.refl _).smul_right b)

lemma gear_comm (a b) (x) :
    Ω (gear Ω a b x) = gear Ω a b (Ω x) :=
  DFunLike.congr_fun (commute_gen Ω a b).exp_right.eq x

variable [CompleteSpace E]

lemma gear_add (a b c d) :
    gear Ω (a+c) (b+d) = gear Ω a b * gear Ω c d := by
  let := NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)
  unfold gear
  rw [add_smul, add_smul, add_add_add_comm, exp_add_of_commute]
  exact ((Commute.one_left _).smul_left a).add_left ((commute_gen Ω c d).smul_left b)

lemma gear_cancel (a b x) : gear Ω a b (gear Ω (-a) (-b) x) = x := by
  have e := gear_add Ω a b (-a) (-b)
  rw [add_neg_cancel, add_neg_cancel, gear_zero] at e
  exact DFunLike.congr_fun e.symm x

lemma gear_contDiff : ContDiff ℂ ω (Function.uncurry (gear Ω)) := by
  refine ContDiff.comp (g := exp) ?_ ((contDiff_fst.smul contDiff_const).add
    (contDiff_snd.smul contDiff_const))
  exact contDiff_iff_contDiffAt.mpr fun x =>
    (analyticAt_exp_of_mem_ball x (by rw [expSeries_radius_eq_top]; exact edist_lt_top ..)).contDiffAt

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
variable {t : ℝ} {S : Set ℝ} {a b : ℝ → ℂ} {u v : ℂ}

lemma gear_deriv (ha : HasDerivWithinAt a u S t)
    (hb : HasDerivWithinAt b v S t) :
    HasDerivWithinAt (fun z => gear Ω (a z) (b z))
      (gear Ω (a t) (b t) * (u • 1 + v • Ω)) S t := by
  let X (z : ℝ) := (a z - a t) • (1 : E →L[ℂ] E) + (b z - b t) • Ω
  have da : HasDerivWithinAt (fun z => a z - a t) u S t := ha.sub_const _
  have db : HasDerivWithinAt (fun z => b z - b t) v S t := hb.sub_const _
  have dx : HasDerivWithinAt X (u • 1 + v • Ω) S t :=
    (da.smul_const (1 : E →L[ℂ] E)).add (db.smul_const Ω)
  have hx : X t = 0 := by simp [X]
  have de : HasFDerivAt exp (1 : (E →L[ℂ] E) →L[ℂ] E →L[ℂ] E) (X t) := by
    rw [hx]
    exact hasFDerivAt_exp_zero
  have h : HasDerivWithinAt (fun z => gear Ω (a z - a t) (b z - b t))
      (u • 1 + v • Ω) S t :=
    (de.restrictScalars ℝ).comp_hasDerivWithinAt t dx
  have heq : (fun z => gear Ω (a z) (b z)) =
      fun z => gear Ω (a t) (b t) * gear Ω (a z - a t) (b z - b t) := by
    funext z
    rw [← gear_add, add_sub_cancel, add_sub_cancel]
  rw [heq]
  let L := (ContinuousLinearMap.mul ℂ _ (gear Ω (a t) (b t))).restrictScalars ℝ
  exact L.hasFDerivAt.comp_hasDerivWithinAt t h

omit [CompleteSpace E] in
private lemma act {f : ℝ → E →L[ℂ] E} {d : E →L[ℂ] E} {y : ℝ → E} {w : E}
    (h : HasDerivWithinAt f d S t) (hy : HasDerivWithinAt y w S t) :
    HasDerivWithinAt (fun z => f z (y z)) (d (y t) + f t w) S t :=
  ((ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt
    t h).clm_apply hy

lemma gear_deriv_apply {y : ℝ → E} {w : E}
    (ha : HasDerivWithinAt a u S t)
    (hb : HasDerivWithinAt b v S t)
    (hy : HasDerivWithinAt y w S t) :
    HasDerivWithinAt (fun z => gear Ω (a z) (b z) (y z))
      (gear Ω (a t) (b t) (w + u • y t + v • Ω (y t))) S t := by
  rw [add_assoc, add_comm w, map_add]
  exact act (gear_deriv Ω ha hb) hy

lemma gear_deriv_neg {y : ℝ → E} {w : E}
    (ha : HasDerivWithinAt a u S t)
    (hb : HasDerivWithinAt b v S t)
    (hy : HasDerivWithinAt y w S t) :
    HasDerivWithinAt (fun z => gear Ω (-a z) (-b z) (y z))
      (gear Ω (-a t) (-b t) (w - u • y t - v • Ω (y t))) S t := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_smul, ← neg_smul]
  exact gear_deriv_apply Ω ha.neg hb.neg hy

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.Turn
