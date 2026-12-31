module

public import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Tray.Shape
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Gaussian calls on slots
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND.Geometry

open NumberTheory.Langlands Probability.Langlands

open ProbabilityTheory

open Slot

variable {C : Ac.{0}} [Tensor C] [Rows C] [QLinear C] {S : LMS C} {E : Type} [NormedAddCommGroup E]
variable {n m : ℕ} {Y : Finset E} {δ : ℝ} {G : Gates (4^n)}
variable {B : Table S n m Y δ G} (T : Tray B)
variable {k l : ℕ}

private theorem reflect {f x} (hx : B.plays f x) (p : Equiv.Perm (Fin m))
    (hp : Function.Involutive p) (t : ℝ) :
    |gap (S.gate (move n p) x) (shift x t) -
      normalCall (dist x (S.gate (move n p) x)) t| ≤ δ := by
  rcases le_total 0 t with ht|ht
  · exact B.gaussian hx p hp t ht
  have H := B.gaussian hx p hp (-t) (neg_nonneg.mpr ht)
  let y := S.gate (move n p) x
  have h : gap y (shift x (-t)) = gap y (shift x t) + t := by
    have hr : rk y = rk x := S.rk_act ..
    have hw := gap_sub_gap_swap (shift y t) x
    have eq : gap x (shift y t) = gap y (shift x t) := by
      rw [← S.gap_gate (move n p), S.gate_shift]
      unfold y
      rw [slide_twice, show p*p=1 from Equiv.ext hp, slide_one]
    rw [gap_shift_left,eq,rk_shift,S.mass,hr] at hw
    linarith
  rw [normalCall_reflect,h,add_sub_add_right_eq_sub] at H
  exact H


private theorem transfer {a d v t : ℝ} (hd : 0 ≤ d) (hv : 0 ≤ v)
    (ha : |a - normalCall d t| ≤ δ) (hdv : |d^2-v| ≤ δ) :
    |a - callPayoff (gaussianReal 0 v.toNNReal) t| ≤ δ + √δ := by
  rw [← show normalCall (√v) t = callPayoff (gaussianReal 0 v.toNNReal) t by rw [normalCall, Real.sq_sqrt hv]]
  refine (abs_sub_le _ _ _).trans (add_le_add ha ((abs_normalCall_sub_le ..).trans ?_))
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  rcases le_total d (√v) with h | h <;>
    nlinarith [abs_le.mp hdv, Real.sq_sqrt hv, Real.sqrt_nonneg v]

theorem Tray.calls (h : k+k ≤ m) {y : E} (hy : y ∈ Y) (t : ℝ) :
    |gap (T.cloud.right k k y) (shift (T.cloud.left k k y) t) -
      callPayoff (gaussianReal 0 (2 * k * ‖y‖ ^ 2 : ℝ).toNNReal) t| ≤ δ + √δ := by
  have H := reflect (T.left (pairBlock h) h hy) _ (Duo.swap_invol (pairBlock h)) t
  rw [T.flips,T.gapLift,T.distance] at H
  apply transfer dist_nonneg (by positivity) H
  rw [mul_assoc,two_mul]
  exact T.disjoint h hy hy

end OAI.ArithmeticGeometry.Langlands.LAND.Geometry
