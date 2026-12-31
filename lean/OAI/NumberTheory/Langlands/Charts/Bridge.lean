module

public import OAI.NumberTheory.Langlands.Charts.Price.RecoveryProof
public import OAI.NumberTheory.Langlands.LMS.DichotomyAPI
public import OAI.NumberTheory.Langlands.DyadicKMAPI
public import OAI.NumberTheory.Langlands.LMS.Convolution
import OAI.NumberTheory.Langlands.BT.ExistsCompletion
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.CAT0FourPointComparison
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Metric ingredients for recovery

`Quad` follows from BT geometry (pass to completion).
The remaining `Bridge` follows from the LMS extremality and convolution APIs.
-/

public section

namespace OAI.NumberTheory.Langlands.Charts

universe u

theorem Volume.quad : Volume.Quad.{u} where
  quad {L} _ _ _ _ _ a b c d := by
    let : Zero L := ⟨a⟩
    obtain ⟨Y, _, f, hf, -⟩ := BT.exists_completion L
    have := BTMetric.rankCC Y
    have : BT.Flat Y := BT.AptAPI.flat Y
    have := BT.cat Y
    have h := CAT0.squared_diagonals (f a) (f b) (f c) (f d)
    simp only [hf.isometry.dist_eq] at h
    rw [dist_comm a d, dist_comm c b]
    linarith

namespace Price

open Geometry.Langlands MeasureTheory.Langlands Probability.Langlands
open _root_.MeasureTheory ArithmeticGeometry.Langlands.Seam

variable {C : Ac.{u}} [Tensor C] [Rows C] {S : LMS C} {A : Row C}

private theorem law (x y : S A) : Law x y where
  prob := ⟨by rw [← ofReal_measureReal, displacement_univ, S.mass]; simp⟩
  int := integrable_displacement ..
  int_sq := (memLp_displacement ..).integrable_sq
  call := integral_max_displacement _ _
  mean := integral_displacement ..
  second := by rw [integral_sq_displacement, ← dist_eq_d₂, dist_comm]

private theorem clip_expr (J : ℝ) {q : ℝ} (hq : 0 < q) (n k : ℕ) :
    LMS.MomentExpr (fun m => clipped J q n (m k)) :=
  .integral k _ (continuous_clip ..)
    ⟨_, fun x => (abs_clip J hq n x).trans (le_mul_of_one_le_right
      (Real.exp_pos _).le (by nlinarith))⟩

private theorem pure [LMS.DichotomyAPI.{u}] (h : Extreme S) : S.Pure := by
  rcases LMS.DichotomyAPI.dichotomy S with hp | ⟨⟨d⟩⟩
  · exact hp
  · obtain ⟨_, x, hne⟩ := d.nontrivial
    have e := h d.f d.g
      (fun y => by linarith [d.rk_eq y])
      (fun y z => by linarith [d.dist_sq y z]) d.continuous_f x
    exact (hne (by linarith [d.rk_eq x])).elim

theorem bridge [LMS.DichotomyAPI.{u}] [LMS.DyadicKMAPI.{u}]
    (hc : LMS.ConvolutionAPI.{u}) : Bridge.{u} where
  law x y := law x y
  square x y J _ hq n :=
    LMS.dyadic_km_sq _ y x (clip_expr J hq n 0)
      (clip_expr J (mul_pos hq hq) (n + n) 1)
      (fun μ hp _ => by
        rw [dyadicConv_succ, dyadicConv_zero, convOrZero_eq_conv]
        exact clipped_conv J hq n)
  convolution h := (hc _).mpr (pure h)

end Price
end OAI.NumberTheory.Langlands.Charts
