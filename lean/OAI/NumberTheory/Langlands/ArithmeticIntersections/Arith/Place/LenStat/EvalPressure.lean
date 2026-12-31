module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalDisp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateSecond
import OAI.Probability.Langlands.CallSquare

/-!
# Continuous coordinates on evaluations and quadratic polarization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
namespace Place.LenStat

open Probability.Langlands

open scoped Ac
open Set _root_.MeasureTheory

variable {R : Arith} {v : R.Place} {A B : R.Bundle} (x y : v.Lat A)

/-- Difference of values at the endpoints. -/
def edge : C(v.Eval, ℝ) :=
  ⟨fun e => e.value y - e.value x, (Eval.continuous_value y).sub (Eval.continuous_value x)⟩

theorem edge_apply (e) : edge x y e = e.value y - e.value x := rfl

theorem norm_edge_le (h : x ≤ y) {b} (hb : 0 ≤ b) (hu : y ≤ BT.shift x b) :
    ‖edge x y‖ ≤ A.rank * b := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (R.rank_nonneg _) hb)).mpr
  intro e
  rw [edge_apply, Real.norm_of_nonneg (sub_nonneg.mpr (e.value_mono h))]
  have := e.value_mono hu
  rwa [Eval.value_shift, add_comm, ← sub_le_iff_le_add] at this

theorem mean_edge :
    (∫ e, edge x y e ∂v.law) = rk y - rk x := by
  simp only [edge_apply]
  rw [integral_sub (integrable_value y) (integrable_value x), integral_value,
    integral_value]

/-- Calls are also edge coordinates. -/
def call (t : ℝ) := edge (BT.shift x t ⊓ y) y

theorem call_apply (t) (e) : call x y t e = callPayoff (e.disp x y) t :=
  (e.call_disp x y t).symm

theorem call_dist (s t) : dist (call x y s) (call x y t) ≤ A.rank * dist s t := by
  apply (ContinuousMap.dist_le (mul_nonneg (R.rank_nonneg _) dist_nonneg)).mpr
  intro e
  change _ ≤ A.rank * _
  rw [call_apply, call_apply, ← e.disp_univ x y]
  exact (callSecants_callPayoff (e.integrable_disp x y)).lipschitzWith.dist_le_mul s t

theorem continuous_call : Continuous (call x y) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨A.rank,R.rank_nonneg _⟩) (call_dist x y)).continuous

theorem integrable_call (b) : IntegrableOn (call x y) (Ioc 0 b) :=
  ((continuous_call x y).integrableOn_Icc).mono_set Ioc_subset_Icc_self

/-- Truncated half second moment. -/
def cost (b : ℝ) : C(v.Eval, ℝ) := ∫ t in Ioc 0 b, call x y t

theorem cost_apply (h : x ≤ y) {b} (hu : y ≤ BT.shift x b) (e) :
    cost x y b e = (∫ z, z ^ 2 ∂(e.disp x y)) / 2 := by
  have p : (∫ z, max (z - 0) 0 ^ 2 ∂(e.disp x y)) = ∫ z, z ^ 2 ∂(e.disp x y) :=
    integral_congr_ae ((e.ae_disp_nonneg x y h).mono fun z hz => by
      dsimp; rw [sub_zero,max_eq_left hz])
  have cutoff : (∫ t in Ioc 0 b, callPayoff (e.disp x y) t) =
      ∫ t in Ioi 0, callPayoff (e.disp x y) t := by
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    intro t ht

    have ht' : b ≤ t := le_of_not_ge (fun k => ht.2 ⟨ht.1,k⟩)
    rw [Eval.call_disp, inf_eq_right.mpr (hu.trans (shift_mono le_rfl ht')), sub_self]
  rw [cost, ContinuousMap.integral_apply (integrable_call ..), ← p,
    ← integral_callPayoff (e.integrable_disp ..), ← cutoff]
  simp_rw [call_apply]
  ring

theorem product [EvalSimplex] (z t : v.Lat B) (h : x ≤ y) (k : z ≤ t)
    {a b c} (ha : y ≤ BT.shift x a) (hb : t ≤ BT.shift z b)
    (hc : y.tensor t ≤ BT.shift (x.tensor z) c) :
    edge x y * edge z t = cost (x.tensor z) (y.tensor t) c -
      (B.rank • cost x y a + A.rank • cost z t b) := by
  ext e
  simp only [ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.add_apply,
    ContinuousMap.smul_apply, smul_eq_mul, edge_apply]
  rw [cost_apply (x.tensor z) (y.tensor t) (Form.tensor_mono h k) hc, cost_apply _ _ h ha, cost_apply _ _ k hb,
    e.disp_tensor, disp_aux_sq_conv (e.memLp_disp ..) (e.memLp_disp ..),
    Eval.disp_univ,Eval.disp_univ,Eval.integral_disp,Eval.integral_disp]
  ring

end Place.LenStat
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
