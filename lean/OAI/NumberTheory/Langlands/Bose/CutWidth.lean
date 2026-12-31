module

public import OAI.NumberTheory.Langlands.Bose.Moment
public import OAI.NumberTheory.Langlands.Tensor.Support
import OAI.NumberTheory.Langlands.Bose.Slab
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Width via a Bose cutoff telescope -/

noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open _root_.MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace
open ArithmeticIntersections.Measurements Tensor

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {b t : ℝ}

/-- Change depth by t; homogeneous functions need only dilate the cutoff. -/
public theorem nu_change (ht : 0 < t) (b) {f : E → ℝ} (hf : Measurable f) :
    (∫ z, f z ∂nu E (b*t)) = ∫ z, t⁻¹ * f (t • z) ∂nu E b := by
  conv_rhs => rw [integral_const_mul, ← integral_map (by fun_prop) hf.aestronglyMeasurable,
    nu_dilate b ht, integral_smul_measure, ENNReal.toReal_ofReal ht.le,
    smul_eq_mul, inv_mul_cancel_left₀ ht.ne']

private def tailSet (u : E) (a : ℝ) := {z : E | a < |⟪u, z⟫|}

private def tail (u : E) (s : Finset E) (a : ℝ) :=
  (tailSet u a).indicator (suppFun s)

variable (u : E) (s : Finset E)

omit [FiniteDimensional ℝ E] in
private theorem mset (a) : MeasurableSet (tailSet u a) :=
  measurableSet_lt measurable_const (by fun_prop)

omit [FiniteDimensional ℝ E] in
private theorem mtail (a) : Measurable (tail u s a) :=
  (continuous_suppFun s).measurable.indicator (mset u a)

private theorem itail (b) {a} (ha : 0 < a) : Integrable (tail u s a) (nu E b) := by
  refine (integrable_indicator_iff (mset u a)).mpr (supp_integrable ?_ s)
  have h := (nu_calls b).integrable_linear (away_inner ha u)
  have ht : tailSet u a ⊆ {z | a ≤ |⟪u, z⟫|} := fun _ hz => (mem_ofPred.mp hz).le
  refine (h.mono_set ht).integrable.mono' (by fun_prop) (ae_of_all _ fun z => ?_)
  simp

private theorem change_tail (ht : 0 < t) (a b) :
    (∫ z, tail u s (t*a) z ∂nu E (b*t)) =
      (∫ z, tail u s a z ∂nu E b) := by
  rw [nu_change ht b (mtail ..)]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  simp only [tail, tailSet, indicator, mem_ofPred, real_inner_smul_right, abs_mul,
    abs_of_pos ht, mul_lt_mul_iff_right₀ ht, suppFun_smul s ht.le]
  split_ifs
  · exact inv_mul_cancel_left₀ ht.ne' _
  · rw [mul_zero]

variable {u} {q : ℕ}

private theorem telescope (hb : 0 < b) (hq : 0 < q) (ht : 0 < t) :
    (∫ z, tail u s t⁻¹ z ∂cutNu E b q) =
      (∫ z, tail u s 1 z - tail u s q z ∂nu E (b*t)) := by
  have h : (0:ℝ) < q := by positivity
  rw [cutNu_integral hb q (itail _ _ _ (by positivity)),
    integral_sub (itail _ _ _ zero_lt_one) (itail _ _ _ h),
    ← change_tail u s ht t⁻¹ b,
    ← change_tail u s (mul_pos h ht) t⁻¹ (b/q),
    mul_inv_cancel₀ ht.ne', mul_assoc, mul_inv_cancel₀ ht.ne', mul_one,
    show b/q * (q*t) = b*t by field_simp]

private theorem diff_limit (hu : u ≠ 0) (hq : 0 < q) (hb : 0 < b) :
    Tendsto (fun t => ∫ z, tail u s t⁻¹ z ∂cutNu E b q) atTop
      (𝓝 (Real.log q * meanWidth s)) := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  let S := {z | |⟪u, z⟫| ∈ Ioo 1 (q:ℝ)}
  have hm : MeasurableSet S := measurableSet_Ioo.preimage (by fun_prop)
  have he : (fun z => tail u s 1 z - tail u s q z) =ᵐ[Λ E] S.indicator (suppFun s) := by
    filter_upwards [ae_abs_inner_ne hu q] with z hz
    simp only [tail, tailSet, indicator, mem_ofPred, S, mem_Ioo]
    grind
  have h := slab_law hu
  have hi : Integrable (S.indicator (suppFun s)) (Λ E) :=
    (integrable_indicator_iff hm).mpr (h.integrable_supp zero_lt_one s)
  have ht := (tendsto_nu (hi.congr he.symm)).comp (tendsto_id.const_mul_atTop hb)
  rw [integral_congr_ae he, integral_indicator hm,
    h.width zero_lt_one hq', div_one] at ht
  exact ht.congr' ((eventually_gt_atTop 0).mono fun _ ht0 => (telescope s hb hq ht0).symm)

public theorem cutNu_width [Nontrivial E] (hq : 0 < q) (hb : 0 < b) (hs : 0 ∈ s) :
    Integrable (suppFun s) (cutNu E b q) ∧
      ∫ z, suppFun s z ∂cutNu E b q = Real.log q * meanWidth s := by
  obtain ⟨u, hu⟩ := exists_ne (0:E)
  let t (n : ℕ) : ℝ := n+1
  have ht : Tendsto t atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hle := cutNu_le (E := E) hb q
  have cv : AECover (cutNu E b q) atTop (fun n => tailSet u (t n)⁻¹) := by
    refine ⟨?_, fun _ => mset ..⟩
    filter_upwards [ae_mono (hle.trans (nu_le _)) (ae_abs_inner_ne hu 0)] with z hz
    exact ht.inv_tendsto_atTop.eventually (gt_mem_nhds ((abs_nonneg _).lt_of_ne' hz))
  have hn : 0 ≤ᵐ[cutNu E b q] suppFun s :=
    ae_of_all _ fun z => by simpa using le_suppFun hs z
  have hi n : IntegrableOn (suppFun s) (tailSet u (t n)⁻¹) (cutNu E b q) :=
    (integrable_indicator_iff (mset ..)).mp
      ((itail u s b (by unfold t; positivity)).mono_measure hle)
  have ht' := (diff_limit s hu hq hb).comp ht
  simp only [Function.comp_def, tail, integral_indicator (mset ..)] at ht'
  exact ⟨cv.integrable_of_integral_tendsto_of_nonneg_ae _ hi hn ht',
    cv.integral_eq_of_tendsto_of_nonneg_ae _ hn hi ht'⟩

end OAI.NumberTheory.Langlands.Bose
