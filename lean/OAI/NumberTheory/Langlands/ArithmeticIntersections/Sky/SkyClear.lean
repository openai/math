module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.SkyGood
import OAI.NumberTheory.Langlands.EN.HeatBudget

/-! # Specialization is isometric on clear states -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky

open EN Lab MeasureTheory

variable {K : LabelKit} {R : Arith} (N : Sky K R) [N.Good]
  {A : Lab K} {x y : State N.gen A}


theorem dist_sun_clear (v : R.Place) (hx : N.height x = 0) (hy : N.height y = 0) :
    dist (N.sun v x) (N.sun v y) = dist x y := by
  have h := (N.world (fun _ : Unit ↦ v)).dist_sun_clear
    (x := x) (y := y) hx hy (v := ()) v.weight_pos
  exact h

theorem dist_fiberSun_clear {v : R.Place} (ω : v.Eval)
    (hx : N.height x = 0) (hy : N.height y = 0) :
    dist (N.fiberSun ω x) (N.fiberSun ω y) = dist x y := by
  let f (i : v.Eval) := dist (N.eval i (N.sun v x)) (N.eval i (N.sun v y)) ^ 2
  have rx := Good.reg_sun (N := N) v x
  have ry := Good.reg_sun (N := N) v y
  have fc : Continuous f := ((N.evalGood v).dist_continuous rx ry).pow 2
  have he : ∫ i, f i ∂v.law = dist x y ^ 2 := by
    rw [← N.dist_sun_clear v hx hy]
    exact (N.evalGood v).integral_dist_sq rx ry
  have hl (i : v.Eval) : f i ≤ dist x y ^ 2 := by
    unfold f
    rw [Good.eval_sun, Good.eval_sun]
    exact pow_le_pow_left₀ dist_nonneg ((N.fiberSun i).dist_le ..) 2
  have hfi : Integrable f v.law :=
    (integrable_const (dist x y ^ 2)).mono' fc.aestronglyMeasurable
      (.of_forall fun i ↦ by rw [Real.norm_of_nonneg (show 0 ≤ f i from sq_nonneg _)]; exact hl i)

  have he' : (fun i ↦ dist x y ^ 2 - f i) =ᵐ[v.law] 0 := by
    apply (integral_eq_zero_iff_of_nonneg (fun i ↦ sub_nonneg.mpr (hl i))
      ((integrable_const _).sub hfi)).mp
    rw [integral_sub (integrable_const _) hfi, he]
    simp
  have hw := congrFun (Measure.eq_of_ae_eq he' (continuous_const.sub fc) continuous_const) ω
  rw [← Good.eval_sun, ← Good.eval_sun]
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (sub_eq_zero.mp hw).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky
