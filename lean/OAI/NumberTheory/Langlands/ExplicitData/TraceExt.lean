module

public import OAI.NumberTheory.Langlands.ExplicitBasic
import OAI.NumberTheory.Langlands.PrimeBasic
import OAI.Analysis.Langlands.LaplaceInterpolation
import OAI.NumberTheory.Langlands.Explicit.PrimeBump

/-!
# Explicit data is recovered from the distribution
-/

public section

noncomputable section

open Complex Set MeasureTheory
open scoped ContDiff

namespace OAI.NumberTheory.Langlands.ExplicitData

open Analysis.Langlands

variable (D : ExplicitData)

lemma shiftSum_congr {f g : ℂ → ℂ} (h : ∀ x ∈ D.pos + D.neg, f x = g x) :
    D.shiftSum f = D.shiftSum g := by
  simp only [shiftSum, Multiset.map_congr rfl
    (fun x hx ↦ h x (Multiset.mem_add.mpr (.inl hx))), Multiset.map_congr rfl
    (fun x hx ↦ h x (Multiset.mem_add.mpr (.inr hx)))]

private def U := Ioo 0 (Real.log 2)

private def den (f : ℝ → ℂ) (x : ℝ) : ℂ := (1 - exp (-2*x)) * f x

private lemma trace_den (f : ℝ → ℂ) (hs : tsupport f ⊆ U) :
    D.trace (den f) = D.shiftSum (fun μ ↦ laplace f (-(1/2+μ))) := by
  have hu (x : ℝ) (h : x ∉ U) : f x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hx ↦ h (hs hx))
  have hn (x : ℝ) (hx : x ≤ 0) : f x = 0 := hu x (fun e ↦ hx.not_gt e.1)
  have hp (m) : f (primeTime m) = 0 :=
    hu _ (fun e ↦ (log_two_le_primeTime m).not_gt e.2)
  have hz : den f 0 = 0 := by simp [den]
  have ht (m) : D.primeTerm (den f) m = 0 := by simp [primeTerm, den, hp]
  rw [trace_eq_half D (fun x hx ↦ by simp [den, hn x hx]), half, hz]
  simp only [ht, tsum_zero, mul_zero, sub_self, zero_add]
  apply shiftSum_congr
  intro μ _
  rw [archDist, hz, mul_zero, zero_add, laplace,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Ioi 0) (μ := volume) (fun x hx ↦ by rw [hn x (by simpa using hx), smul_zero])]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [archIntegrand, hz, den, mul_zero, sub_zero, smul_eq_mul]
  rw [mul_left_comm, mul_div_cancel_left₀]
  exact norm_pos_iff.mp (by rw [norm_archDen hx]; exact archDen_pos hx)

variable {D D' : ExplicitData}
  (h : ∀ f, ContDiff ℝ ∞ f → HasCompactSupport f → D.trace f = D'.trace f)

include h

lemma shiftSum_eq_of_trace_eq : D.shiftSum = D'.shiftSum := by
  funext g
  let s := D.pos + D.neg + (D'.pos + D'.neg)
  let a (μ : ℂ) := -(1/2+μ)
  have aa (μ) : a (a μ) = μ := by unfold a; ring
  have hne : U.Nonempty := nonempty_Ioo.mpr (Real.log_pos (by norm_num))
  obtain ⟨f,hf,hc,hs,he⟩ :=
    exists_laplace_interpolate isOpen_Ioo hne (s.map a).toFinset (g ∘ a)
  have eq (μ) (hm : μ ∈ s) : laplace f (a μ) = g μ := by
    rw [he, Function.comp_apply, aa]
    exact Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨μ,hm,rfl⟩)
  have ha : ContDiff ℝ ∞ (fun x : ℝ ↦ -2 * (x : ℂ)) :=
    contDiff_const.mul ofRealCLM.contDiff
  have et := h (den f) ((contDiff_const.sub ha.cexp).mul hf) hc.mul_left
  rw [D.trace_den f hs, D'.trace_den f hs,
    D.shiftSum_congr (fun μ hm ↦ eq μ (Multiset.mem_add.mpr (.inl hm))),
    D'.shiftSum_congr (fun μ hm ↦ eq μ (Multiset.mem_add.mpr (.inr hm)))] at et
  exact et

lemma coeff_eq_of_trace_eq : D.coeff = D'.coeff := by
  funext m
  obtain ⟨f,hf,hc,hs,he,_,ho⟩ := Explicit.exists_prime_bump m
    (isOpen_Ioi.mem_nhds (primeTime_pos m))
  have ht (x) (hx : x ≤ 0) : f x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hx.not_gt (hs h))
  have hp (D : ExplicitData) :
      (∑' n, D.primeTerm f n) = primeWeight m * D.coeff m := by
    rw [tsum_eq_single m]
    · simp [primeTerm, he]
    · intro n hn; simp [primeTerm, ho n hn]
  have e := h f hf hc
  rw [trace_eq_half D ht, trace_eq_half D' ht, half, half, shiftSum_eq_of_trace_eq h,
    add_left_inj, ht 0 le_rfl, mul_zero, mul_zero, sub_zero, sub_zero, hp, hp] at e
  exact mul_left_cancel₀ (ofReal_ne_zero.mpr (primeWeight_pos m).ne') e

lemma logQ_eq_of_trace_eq : D.logQ = D'.logQ := by
  obtain ⟨f,hf,hc,_,he,_⟩ := Explicit.exists_bump (x := 0) Filter.univ_mem
  have e := h f hf hc
  have hp : D.primeTerm = D'.primeTerm := by funext; simp [primeTerm, coeff_eq_of_trace_eq h]
  simp only [trace, half, hp, shiftSum_eq_of_trace_eq h, neg_zero, he, map_add, map_sub,
    map_one, mul_one, map_div₀, conj_ofReal, map_ofNat] at e
  apply ofReal_injective
  linear_combination -e

lemma ext_of_trace_eq (hn : D.neg = D'.neg) : D = D' :=
  ExplicitData.ext (coeff_eq_of_trace_eq h) (logQ_eq_of_trace_eq h)
    (pos_eq_of_shiftSum (shiftSum_eq_of_trace_eq h) hn) hn

lemma trace_eq_of_trace_eq : D.trace = D'.trace := by
  have hp : D.primeTerm = D'.primeTerm := by funext; simp [primeTerm, coeff_eq_of_trace_eq h]
  funext f
  simp only [trace, half, hp, logQ_eq_of_trace_eq h, shiftSum_eq_of_trace_eq h]

end OAI.NumberTheory.Langlands.ExplicitData
