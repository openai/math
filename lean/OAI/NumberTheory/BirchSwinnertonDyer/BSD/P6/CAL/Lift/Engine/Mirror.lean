module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine.Count
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine.Poisson

/-!
# Theta sum and inversion
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Asymptotics Set MeasureTheory UpperHalfPlane
open CongruenceSubgroup
open scoped Topology ComplexConjugate ModularForm MatrixGroups Manifold Real
local notation "ii" => Complex.I

namespace Braid

attribute [local instance] shells

theorem theta_sum (z : ℍ) :
    HasSum (fun x => beat (wt x * (z : ℂ))) (theta z) := by
  let f (n : ℕ) := beat (n * (z : ℂ))
  have h : HasSum (fun n => buds n * f n) (theta z) :=
    (theta_qseries z).congr_fun (fun n => by
      simp only [count,f,beat_nat]
      simp [Function.Periodic.qParam,beat])
  have s : Summable (fun x : Sigma Shell => f x.1) := by
    apply Summable.of_norm
    refine (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun _ => (hasSum_fintype _).summable, h.summable.norm.congr (fun n => ?_)⟩
    simp [buds,tsum_fintype]
  have h' : HasSum (fun x : Sigma Shell => f x.1) (theta z) := by
    rw [← h.tsum_eq]
    have k := s.hasSum
    rw [s.tsum_sigma] at k
    simpa [tsum_fintype,buds] using k
  have u := (Equiv.sigmaFiberEquiv wt).symm.hasSum_iff.mpr h'
  exact u

def chords : ℤ × ℤ ≃ L where
  toFun x := ⟨x.2,x.1⟩
  invFun x := (x.im,x.re)
  left_inv _ := rfl
  right_inv _ := rfl

variable {t : ℝ}

private theorem soaring (ht : 0 < t) (b n : ℤ) :
    beat (wt (chords (b,n)) * (pt 0 t : ℂ)) =
    bow (7*t/2*b^2 + (2*t)*(n + -b/2)^2) (0+0*n) := by
  rw [← bow_eq_beat]
  congr 1
  · have h : (wt (chords (b,n)) : ℝ) =
        n^2 - (n:ℝ)*b + 2*(b:ℝ)^2 := by
      exact_mod_cast (wt_quad (chords (b,n)))
    simp [pt_im 0 ht,h]
    ring
  · simp [pt_re 0 ht]

def lilt (t : ℝ) (b k : ℤ) :=
  bow (7*t/2*b^2 + (2*t)⁻¹*k^2) (-b/2*k)

theorem lilt_sum (ht : 0 < t) : Summable (Function.uncurry (lilt t)) := by
  simpa only [zero_add,add_zero] using! bow_sum
    (show 0 < 7*t/2 by positivity) (show 0 < (2*t)⁻¹ by positivity)
    0 0 0 (fun b k => -b/2*k)

theorem lilt_flip (b k : ℤ) :
    lilt (1/(7*t)) b k = lilt t k b := by
  unfold lilt
  rw [show 7*(1/(7*t))/2 = (2*t)⁻¹ by ring,
      show (2*(1/(7*t)))⁻¹ = 7*t/2 by rw [mul_inv,one_div,inv_inv]; ring]
  congr 1 <;> ring

theorem lilt_rule (ht : 0 < t) :
    √(2*t) * theta (pt 0 t) = ∑' b, ∑' k, lilt t b k := by
  have h := chords.hasSum_iff.mpr (theta_sum (pt 0 t))
  rw [← h.tsum_eq,h.summable.tsum_prod, ← tsum_mul_left]
  refine tsum_congr (fun b => ?_)
  simp only [Function.comp_apply,soaring ht]
  rw [bow_swap (by positivity),mul_inv_cancel_left₀ (by rw [Ne,Complex.ofReal_eq_zero]; positivity)]
  simp [lilt]

theorem vert (ht : 0 < t) :
    theta (pt 0 (1/(7*t))) = √7 * t * theta (pt 0 t) := by
  have hs : 0 < 1/(7*t) := by positivity
  apply mul_left_cancel₀ (by rw [Ne,Complex.ofReal_eq_zero]; positivity : (√(2*(1/(7*t))) : ℂ) ≠ 0)
  have e : √(2*(1/(7*t))) * (√7 * t) = √(2*t) := by
    nth_rw 2 [← Real.sqrt_sq ht.le]
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp

  rw [lilt_rule hs, ← mul_assoc,show
      (√(2*(1/(7*t))) : ℂ)*(√7 * (t:ℂ)) = √(2*t) by exact_mod_cast e, lilt_rule ht]
  simp only [lilt_flip]
  exact (lilt_sum ht).tsum_comm

end Braid

theorem theta_inversion {z w : ℍ} (hw : (w : ℂ) = -1 / (7 * (z : ℂ))) :
    theta w = -ii * Real.sqrt 7 * (z : ℂ) * theta z := by
  let U := {x : ℂ | 0 < x.im}
  let f := theta ∘ ofComplex
  let s (x : ℂ) := -1 / (7*x)
  have hf : AnalyticOnNhd ℂ f U :=
    (UpperHalfPlane.mdifferentiable_iff.mp (theta_qseries.holo zero_lt_one)).analyticOnNhd
      (isOpen_lt continuous_const Complex.continuous_im)
  have nz x (h : x ∈ U) : 7*x ≠ 0 :=
    mul_ne_zero (by norm_num) (fun e => (show 0 < x.im from h).ne' (by rw [e]; rfl))
  have hm : MapsTo s U U := by
    intro x h
    change 0 < (s x).im
    have nh := Complex.normSq_pos.mpr (nz x h)
    have xp : 0 < x.im := h
    simp [s,Complex.div_im]

    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by simpa using nh)
  suffices EqOn (f ∘ s) (fun x => -ii * √7 * x * f x) U by
    simpa [f,show s z = w from hw.symm] using this (show (z : ℂ) ∈ U from z.im_pos)

  have hs : AnalyticOnNhd ℂ s U :=
    analyticOnNhd_const.div (analyticOnNhd_const.mul analyticOnNhd_id) nz
  refine (hf.comp hs hm).eqOn_of_preconnected_of_frequently_eq
    ((analyticOnNhd_const.mul analyticOnNhd_id).mul hf) ?_
    (show ii ∈ U from (zero_lt_one (α := ℝ))) ?_
  · exact (convex_halfSpace_gt Complex.imLm.isLinear 0).isPreconnected

  · have t : Tendsto (fun r : ℝ => ii * r) (𝓝[≠] 1) (𝓝[≠] ii) := by
      have e : ii * ↑(1:ℝ) = ii := by simp
      conv_rhs => rw [← e]
      refine (continuous_const.mul Complex.continuous_ofReal).continuousWithinAt.tendsto_nhdsWithin ?_
      intro r hr q
      exact hr (Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero q))
    apply t.frequently
    refine (eventually_nhdsWithin_of_eventually_nhds ?_).frequently
    filter_upwards [lt_mem_nhds zero_lt_one] with r hr
    have e : s (ii*r) = pt 0 (1/(7*r)) := by
      rw [coe_pt _ (by positivity)]
      unfold s
      push_cast
      have : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      field_simp
      linear_combination - Complex.I_sq
    have j : ii*r = (pt 0 r : ℂ) := by simp [coe_pt _ hr]
    simp only [f,Function.comp_apply,e,ofComplex_apply,Braid.vert hr]

    rw [j,ofComplex_apply, ← j]
    linear_combination √7 * r * theta (pt 0 r) * Complex.I_sq

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift.Engine
