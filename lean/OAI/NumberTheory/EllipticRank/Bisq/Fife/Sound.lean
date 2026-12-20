module
public import OAI.NumberTheory.EllipticRank.Bisq.Fife.Chop
public import OAI.NumberTheory.EllipticRank.Oscillator.Clay.Knob

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bisque
open Square Igneous NSA Growth ScaleSeq HX HX.Obj Archive Tally
set_option synthInstance.maxSize 4096

variable {z : Archive}
open Igneous.Radio Ramp
open scoped Rack

variable {E : EC.Env}

theorem tone : 0 < alpha := by trop

theorem master : XTR.precision.Mod alpha ∧ XTR.precision.Mod alpha⁻¹ := by trop

theorem coord {v : Temp E} (mv : Audible v) (i) : XTR.precision.Mod (v i) := by
  have e : hlog 2 * (v i)^2 ≤ XTR.sigma v (silence E)^2 := by
    standardize
    simp only [tsum_fintype,sub_zero]
    rw [Real.sq_sqrt (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Finset.single_le_sum (f := fun j => (v j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have n : 0 ≤ XTR.sigma v (silence E) := by standardize; positivity
  unfold Audible loud volume at mv
  trop [hlog_two]

theorem hush : loud (silence E) = 0 := by
  unfold loud volume
  rw [show XTR.sigma (silence E) (silence E) = 0 by standardize; simp, mul_zero]

theorem faint (E) : Audible (silence E) := by rw [Audible,hush]; trop

variable (v w : Temp E)

theorem vol_nn : 0 ≤ volume v w :=
  mul_nonneg tone.le (by standardize; positivity)

theorem vol_comm : volume v w = volume w v := by
  unfold volume; congr 1
  standardize
  simp only [sub_sq_comm]

theorem spin_loud (p) : loud (XTR.spin p v) = loud v := by
  unfold loud volume; congr 1
  standardize
  congr 2
  exact p.symm.tsum_eq (fun j => (v j - 0)^2)

variable {v w}

theorem vol_mod (mv : Audible v) (mw : Audible w) : topS.Mod (volume v w) := by
  have d : XTR.sigma v w ^ 2 ≤
      2 * (XTR.sigma v (silence E)^2 + XTR.sigma w (silence E)^2) := by
    standardize
    simp only [tsum_fintype,sub_zero]
    rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
        ← mul_add]
    push_cast
    rw [mul_left_comm 2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by linarith only [sq_nonneg (v i + w i)]
  have dv := vol_nn v (silence E)
  have dw := vol_nn w (silence E)
  unfold Audible loud volume at *
  trop

open Classical in
def tooth (v : Temp E) : Tooth := if Soft v then fine else big

theorem crisp (mv : Audible v) :
    topS.Tiny (Normal.htail (loud v) (-(tooth v).radius)) := by
  have h : -(tooth v).radius + loud v ^ 2 ≤ -hlog (Q 2000000) := by
    have d : 0 ≤ loud v := vol_nn ..
    unfold tooth
    split
    · rename_i p; unfold Soft at p
      change -Q 980 + _ ≤ _
      trop
    · unfold Audible at mv
      change -Q 1240000 + _ ≤ _
      trop
  have p := Q_pos 2000000
  have b : hexp (-(tooth v).radius + loud v ^ 2) ≤ (Q 2000000)⁻¹ := by
    generalize (tooth v).radius = r at *
    standardize with h p
    apply le_trans (Real.exp_le_exp.mpr h)
    rw [Real.exp_neg,Real.exp_log p]
  trop [Normal.htail_exp (loud v) (-(tooth v).radius)]
