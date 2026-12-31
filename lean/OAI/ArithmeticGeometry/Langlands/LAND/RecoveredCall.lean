module

public import OAI.NumberTheory.Langlands.Charts.Volume.Recovery
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Fabric.Pull
public import OAI.NumberTheory.Langlands.Gaussian.NormalCallCLT
public import OAI.NumberTheory.Langlands.LMS.Convolution
public import OAI.NumberTheory.Langlands.LMS.Embedding
import OAI.Geometry.Langlands.RelativeDisplacement

/-! # A dyadic call bound in realizations which lift a page pair into a pure subsystem -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology Classical

namespace OAI.ArithmeticGeometry.Langlands.LAND

open Geometry.Langlands NumberTheory.Langlands Probability.Langlands


open ArithmeticIntersections.Sep _root_.MeasureTheory ProbabilityTheory

variable {C : Ac.{0}} [Tensor C] [Rows C] {H : Charts C} {V : H.Volume}
variable {F : Fabric C} {S : LMS F.C}
variable {T : LMS C} (e : S.Embedding (F.pull T))

private inductive Lift : {A : Row C} → T A → T A → Prop where
| intro {B} (x y : S B) : Lift (F.view (e x)) (F.view (e y))

private lemma disp_lift {B} (x y : S B) :
    displacement (F.view (e x)) (F.view (e y)) = displacement x y := by
  change displacement (e x) (e y) = _
  apply displacement_eq _ _ (integrable_displacement ..)
  intro s
  rw [callPayoff_displacement, ← e.map_shift, e.gap_map]

private lemma view_mul {B} (x y : S B) :
    T.mul (F.view (e x)) (F.view (e y)) = F.view (e (S.mul x y)) := by
  rw [e.map_mul]
  rfl

private lemma square {A} {x y : T A}
    (hp : S.Convolution) (hx : Lift e x y) :
    Lift e (T.mul x x) (T.mul y y) ∧
    displacement (T.mul x x) (T.mul y y) = displacement x y ∗ displacement x y := by
  cases hx
  erw [view_mul, view_mul, disp_lift, disp_lift, hp]
  exact ⟨.intro .., rfl⟩

lemma realized_call_bound (r : V.Realization) (e : S.Embedding (F.pull r.S))
    (hp : S.Convolution)
    {A} (x y : H (F.drop A)) (hx : ∃ a : S A, F.view (e a) = r.point x)
    (hy : ∃ a : S A, F.view (e a) = r.point y)
    (hk : rk (r.point y) = rk (r.point x))
    {t ε : ℝ} (ht : 0 ≤ t) (he : 0 < ε) :
    ∀ᶠ k in atTop,
      gap (r.point (H.sq y k)) (shift (r.point (H.sq x k)) (√(2^k)*t)) ≤
        √(2^k)*(normalCall (dist (r.point x) (r.point y)) t + ε) := by
  have h k : Lift e (r.point (H.sq x k)) (r.point (H.sq y k)) := by
    induction k with
    | zero =>
      obtain ⟨_,hx⟩ := hx
      obtain ⟨_,hy⟩ := hy
      change Lift e (r.point x) (r.point y)
      rw [← hx, ← hy]
      exact .intro ..
    | succ k ih =>
      change Lift e (r.point (H.mul (H.sq x k) (H.sq x k))) (r.point (H.mul (H.sq y k) (H.sq y k)))
      rw [r.mul, r.mul]
      exact (square e hp ih).1
  let μ k := displacement (r.point (H.sq x k)) (r.point (H.sq y k))
  simp only [← callPayoff_displacement]
  refine Gaussian.dyadic_call (μ := μ) ?_ ?_ ?_ ht he
  · intro k
    change displacement (r.point (H.mul (H.sq x k) (H.sq x k))) (r.point (H.mul (H.sq y k) (H.sq y k))) = _
    rw [r.mul, r.mul]
    exact (square e hp (h k)).2
  · change IsCenteredL2 (displacement (r.point x) (r.point y))
    refine ⟨⟨?_⟩,(memLp_displacement ..).integrable_sq, ?_⟩
    · rw [← ENNReal.toReal_eq_one_iff, ← measureReal_def, displacement_univ, r.S.mass]
    rw [integral_displacement, hk, sub_self]
  · have hc : ∫ z, z ∂μ 0 = 0 := by
      change ∫ z, z ∂(displacement (r.point x) (r.point y)) = 0
      rw [integral_displacement, hk, sub_self]
    erw [variance_of_integral_eq_zero (by fun_prop) hc, dist_eq_d₂]
    exact integral_sq_displacement (r.point x) (r.point y)

end OAI.ArithmeticGeometry.Langlands.LAND
