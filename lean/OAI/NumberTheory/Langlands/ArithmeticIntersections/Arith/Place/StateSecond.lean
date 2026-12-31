module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateBody
public import OAI.MeasureTheory.Langlands.CoordSimplex
import OAI.Probability.Langlands.CallSquare
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EdgeLocal
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Boundary coordinate products

On tensorizing states, products of coordinates can be expressed by second moments
of displacement, since tensorization gives convolution. And second moments are
continuous functions in the closed span of length coordinates, by integrating the call.
Thus the expression extends to the boundary, i.e., the closure of the tensorizing locus.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

open scoped Ac

variable {R : Arith}

open _root_.MeasureTheory Set

theorem disp_aux_sq_conv {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    (∫ z, z ^ 2 ∂(μ ∗ ν)) = ν.real univ * (∫ x, x ^ 2 ∂μ) + μ.real univ * (∫ y, y ^ 2 ∂ν)
      + 2 * ((∫ x, x ∂μ) * (∫ y, y ∂ν)) := by
  rw [Measure.conv, integral_map measurable_add.aemeasurable (by fun_prop)]
  have e (x y : ℝ) : (x + y) ^ 2 = x ^ 2 + y ^ 2 + 2 * (x * y) := by ring
  simp_rw [e]
  have h₁ := hμ.integrable_sq.comp_fst ν
  have h₂ := hν.integrable_sq.comp_snd μ
  have h₃ := (hμ.integrable (by norm_num)).mul_prod (hν.integrable (by norm_num))
  have h₁₂ : Integrable (fun z => z.1 ^ 2 + z.2 ^ 2) (μ.prod ν) := h₁.add h₂
  simp only [id] at h₁ h₂ h₃
  rw [integral_add h₁₂ (h₃.const_mul 2), integral_add h₁ h₂, integral_const_mul,
    integral_prod_mul (fun x => x) (fun y => y), integral_fun_fst (fun x => x ^ 2), integral_fun_snd (fun x => x ^ 2)]
  rfl

private theorem submodule_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (S : Submodule ℝ E) (hS : IsClosed (S : Set E))
    {μ : Measure ℝ} {f : ℝ → E} (hi : Integrable f μ) (h : ∀ t, f t ∈ S) :
    ∫ t, f t ∂μ ∈ S := by
  apply (Submodule.Quotient.mk_eq_zero S).mp
  change S.mkQL _ = 0
  have hz (t) : S.mkQL (f t) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr (h t)
  rw [← S.mkQL.integral_comp_comm hi]
  simp [hz]

namespace Boundary

open Probability.Langlands

open MeasureTheory.Langlands.CoordSimplex

variable {v : R.Place} {A B : R.Bundle} (x y : v.Lat A)

def callCoord (t : ℝ) : C(v.Boundary, ℝ) :=
  coord v ((BT.shift x t ⊓ y).difference y)

theorem callCoord_apply (t) (p : v.Boundary) :
    callCoord x y t p = callPayoff (p.isState.disp x y) t := by
  rw [IsState.call_disp, IsState.call, p.isState.value_sub (Lat.edge_difference inf_le_right)]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem continuous_callCoord : Continuous (callCoord x y) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨A.rank, R.rank_nonneg _⟩) ?_).continuous
  intro s t
  refine (ContinuousMap.dist_le (by positivity)).mpr (fun p => ?_)
  rw [callCoord_apply, callCoord_apply]
  change _ ≤ A.rank * _
  rw [← p.isState.disp_univ x y]
  exact (callSecants_callPayoff (p.isState.integrable_disp ..)).lipschitzWith.dist_le_mul s t

theorem integrable_callCoord : IntegrableOn (callCoord x y) (Ioi 0) := by
  obtain ⟨_, t, _, ht⟩ := x.near_pair y
  change y ≤ BT.shift x t at ht
  have hz : IntegrableOn (callCoord x y) (Ioi t) := by
    have u : IntegrableOn (fun _ => (0 : C(v.Boundary, ℝ))) (Ioi t) :=
      integrableOn_zero (ε' := C(v.Boundary, ℝ))
    refine u.congr_fun ?_ measurableSet_Ioi
    intro r h
    ext p
    rw [callCoord_apply, IsState.call_disp]
    exact (p.isState.call_eq_zero x y
      (ht.trans (shift_mono le_rfl (le_of_lt h)))).symm
  refine (((continuous_callCoord x y).integrableOn_Icc (μ := volume)
    (a := 0) (b := t)).union hz).mono_set ?_
  intro r h
  exact (le_or_gt r t).imp (fun k => ⟨le_of_lt h, k⟩) id

def second : C(v.Boundary, ℝ) :=
  (2 : ℝ) • ((∫ t in Ioi 0, callCoord x y t) + ∫ t in Ioi 0, callCoord y x t)

theorem second_mem : second x y ∈ span (coord v) := by
  have aux (a b : v.Lat A) : ∫ t in Ioi 0, callCoord a b t ∈ span (coord v) :=
    submodule_integral _ (span_closed _) (integrable_callCoord a b) (fun _ => mem_span (coord v) _)
  exact (span (coord v)).smul_mem _ ((span _).add_mem (aux x y) (aux y x))

theorem second_apply (p : v.Boundary) :
    second x y p = ∫ z, z ^ 2 ∂(p.isState.disp x y) := by
  rw [second, ContinuousMap.smul_apply, ContinuousMap.add_apply,
    ContinuousMap.integral_apply (integrable_callCoord x y),
    ContinuousMap.integral_apply (integrable_callCoord y x),
    integral_sq_eq_callPayoff (p.isState.memLp_disp ..), IsState.map_neg_disp]
  simp only [callCoord_apply, smul_eq_mul]

variable {x y}

theorem mul_as_second {X Y} (h : x.Edge y X) {a b : v.Lat B} (k : a.Edge b Y) :
    coord v X * coord v Y =
      (2 : ℝ)⁻¹ • (second (x.tensor a) (y.tensor b) -
        (B.rank • second x y + A.rank • second a b)) := by
  apply DFunLike.coe_injective
  refine Continuous.ext_on dense (map_continuous _) (map_continuous _) ?_
  intro p ht
  rw [ContinuousMap.mul_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
    ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.smul_apply]
  rw [second_apply, second_apply, second_apply, ht _ _ _ _,
    disp_aux_sq_conv (p.isState.memLp_disp ..) (p.isState.memLp_disp ..)]
  rw [IsState.disp_univ, IsState.disp_univ, IsState.integral_disp, IsState.integral_disp,
    p.isState.value_sub h, p.isState.value_sub k]
  change p.len X * p.len Y = _
  simp only [smul_eq_mul]
  ring

theorem coord_off {X} (h : ¬ v.IsLocal X) : coord v X = 0 :=
  ContinuousMap.ext fun p => p.isState.off h

theorem good (v : R.Place) : Good (coord v) where
  injective := injective
  one := by
    have e : coord v (v.window 0 1) = 1 := by
      ext p
      change p.len _ = 1
      rw [p.isState.window]
      norm_num [width]
    rw [← e]
    exact mem_span _ _
  mul X Y := by
    by_cases hx : v.IsLocal X
    swap
    · simp [coord_off hx]
    by_cases hy : v.IsLocal Y
    swap
    · simp [coord_off hy]
    obtain ⟨A,x,-,h⟩ := hx.exists_edge
    obtain ⟨B,y,-,k⟩ := hy.exists_edge
    rw [mul_as_second h k]
    let S := span (coord v)
    exact S.smul_mem _ (S.sub_mem (second_mem _ _)
      (S.add_mem (S.smul_mem _ (second_mem _ _)) (S.smul_mem _ (second_mem _ _))))

end Boundary
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
