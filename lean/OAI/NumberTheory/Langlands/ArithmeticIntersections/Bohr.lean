module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PurePoint
public import OAI.Analysis.Langlands.Char
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A generic recurrence filter

Along an ultrafilter of shifts, phases return to one while Fourier transforms
of diffuse measures return to zero.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

open MeasureTheory Function Filter
open scoped ENNReal NNReal ComplexConjugate
open Multiplicative
open scoped Topology

private abbrev avg {E : Type*} [AddCommMonoid E] [SMul ℝ E] (n : ℕ) (f : ℕ → E) :=
  (n:ℝ)⁻¹ • ∑ i ∈ Finset.range n, f i

/-- Large if the complement has an indicator majorized by a Cesàro-null sequence. -/
private def density : Filter ℕ where
  sets := {s | ∃ f : ℕ → ℝ, 0 ≤ f ∧ (∀ i ∉ s, 1 ≤ f i) ∧
    Tendsto (avg · f) atTop (𝓝 0)}
  univ_sets := ⟨0,le_rfl,by simp,tendsto_const_nhds.cesaro_smul⟩
  sets_of_superset := by
    rintro s t ⟨f,p,r,h⟩ hs
    exact ⟨f,p,fun i hi ↦ r i (mt (@hs i) hi),h⟩
  inter_sets := by
    rintro s t ⟨f,p,r,h⟩ ⟨g,q,k,l⟩
    refine ⟨f+g,add_nonneg p q,?_,?_⟩
    · intro i hi
      by_cases e : i ∈ s
      · exact le_add_of_nonneg_of_le (p i) (k i fun a ↦ hi ⟨e,a⟩)
      · exact le_add_of_le_of_nonneg (r i e) (q i)
    · simpa [avg, Finset.sum_add_distrib, mul_add] using h.add l

private instance : density.NeBot := by
  constructor
  intro h
  obtain ⟨f,p,r,l⟩ := show ∅ ∈ density by simp [h]
  apply not_le.mpr (show (0:ℝ) < 1 from zero_lt_one)
  refine le_of_tendsto_of_tendsto' (tendsto_const_nhds.cesaro_smul) l fun n ↦ ?_
  exact smul_le_smul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ r i (by simp)) (by positivity)

private lemma density_atTop : density ≤ atTop := by
  classical
  intro s hs
  exact ⟨fun i ↦ if i ∈ s then 0 else 1, fun i ↦ by simp; split <;> simp,
    by simp +contextual, (tendsto_const_nhds.congr'
      (Eventually.mono hs fun i hi ↦ (ite_eq_left hi).symm)).cesaro_smul⟩

private lemma density_tendsto {f : ℕ → ℂ}
    (hf : Tendsto (fun n ↦ avg n fun i ↦ ‖f i‖ ^ 2) atTop (𝓝 0)) :
    Tendsto f density (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  simp only [dist_zero_right]
  refine ⟨fun i ↦ ‖f i‖ ^ 2 / ε^2, fun i ↦ by simp; positivity, ?_, ?_⟩
  · intro i hi
    exact (one_le_div₀ (by positivity)).mpr (pow_le_pow_left₀ he.le (not_lt.mp hi) 2)
  · simpa [avg, ← Finset.sum_div, mul_div_assoc] using hf.div_const (ε^2)

variable {μ : Measure ℝ}

private lemma avg_integral {F : ℕ → ℝ → ℂ} {b : ℝ → ℝ} (hb : Integrable b μ)
    (hi : ∀ n, Integrable (F n) μ)
    (he : ∀ n x, ‖F n x‖ ≤ b x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n ↦ avg n fun i ↦ F i x) atTop (𝓝 0)) :
    Tendsto (fun n ↦ avg n fun i ↦ ∫ x, F i x ∂μ) atTop (𝓝 0) := by
  simp only [avg, ← integral_finsetSum _ (fun i _ ↦ hi i), ← integral_smul]
  rw [← show (∫ _, (0:ℂ) ∂μ) = 0 by simp]
  refine tendsto_integral_of_dominated_convergence b
    (fun n ↦ ((integrable_finsetSum _ (fun i _ ↦ hi i)).smul _).1) hb ?_ hl
  intro n
  filter_upwards with x
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  rcases n with _|n
  · simpa using (norm_nonneg _).trans (he 0 x)
  · rw [inv_mul_le_iff₀ (by positivity)]
    simpa using norm_sum_le_of_le (Finset.range (n+1)) (fun i _ ↦ he i x)

variable {d : ℝ}

private lemma avg_time (t : ℝ) (ht : timeChar t (ofAdd d) ≠ 1) :
    Tendsto (fun n ↦ avg n fun i ↦ timeChar t (ofAdd (d * i))) atTop (𝓝 0) := by
  simp_rw [avg, mul_comm d, ← nsmul_eq_mul, ofAdd_nsmul, map_pow, geom_sum_eq ht]
  have hc := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine squeeze_zero_norm (a := fun n : ℕ ↦ (n:ℝ)⁻¹ * (2 / ‖timeChar t (ofAdd d) - 1‖)) ?_
    (by simpa using hc.mul_const (2 / ‖timeChar t (ofAdd d) - 1‖))
  intro n
  rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_div]
  gcongr
  exact (norm_sub_le _ _).trans (by norm_num)

private lemma ae_nonalias [NullSingletonClass μ] (hd : d ≠ 0) (y : ℝ) :
    ∀ᵐ x ∂μ, timeChar (x-y) (ofAdd d) ≠ 1 := by
  apply Set.Countable.measure_zero
  refine (Set.countable_range (fun n : ℤ ↦ n * (2 * Real.pi) / d + y)).mono ?_
  intro x hx
  obtain ⟨n,e⟩ := Complex.exp_eq_one_iff.mp (show timeChar (x-y) (ofAdd d) = 1 from not_not.mp hx)
  refine ⟨n, (eq_sub_iff_add_eq).mp ((div_eq_iff hd).mpr ?_)⟩
  simpa using congrArg Complex.im e.symm

variable {f : ℝ → ℂ}

private lemma int_phase (hf : Integrable f μ) (x : Multiplicative ℝ) :
    Integrable (fun t ↦ timeChar t x * f t) μ :=
  hf.bdd_smul 1 (by unfold timeChar; simp_rw [timeExp_apply]; fun_prop)
    (ae_of_all _ fun t ↦ (norm_timeChar t x).le)

private lemma density_diffuse [NullSingletonClass μ] (hd : d ≠ 0) (hf : Integrable f μ) :
    Tendsto (fun i : ℕ ↦ ∫ t, timeChar t (ofAdd (d*i)) * f t ∂μ) density (𝓝 0) := by
  let F (i : ℕ) (t : ℝ) := timeChar t (ofAdd (d*i)) * f t
  let g (i : ℕ) := ∫ t, F i t ∂μ
  apply density_tendsto (f := g)
  suffices Tendsto (fun n ↦ avg n fun i ↦ g i * conj (g i)) atTop (𝓝 0) by
    apply Complex.isometry_ofReal.isEmbedding.tendsto_nhds_iff.mpr
    simpa [avg, Function.comp_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] using this
  change Tendsto (fun n ↦ avg n fun i ↦ g i * conj (∫ t, F i t ∂μ)) _ _
  simp_rw [← integral_conj, ← integral_const_mul]
  refine avg_integral (hf.norm.const_mul (∫ t, ‖f t‖ ∂μ))
    (fun i ↦ (Complex.conjCLE.toContinuousLinearMap.integrable_comp (int_phase hf _)).const_mul _) ?_ ?_
  · intro i y
    rw [norm_mul]
    exact mul_le_mul (by simpa [g, F] using norm_integral_le_integral_norm (μ := μ) (F i))
      (by simp [F]) (by positivity) (by positivity)
  · filter_upwards with y
    simp_rw [g, ← integral_mul_const]
    refine avg_integral (hf.norm.mul_const ‖f y‖) (fun i ↦ (int_phase hf _).mul_const _)
      (by simp [F]) ?_
    filter_upwards [ae_nonalias hd y] with x hx
    simpa only [avg, smul_mul_assoc, Finset.sum_mul, sub_eq_add_neg, timeChar_add_apply,
      F, map_mul, conj_timeChar, mul_mul_mul_comm _ (f x), zero_mul] using
      (avg_time _ hx).mul_const (f x * conj (f y))

private def u := Ultrafilter.of density

/-- A generic recurrent ultrafilter of spacings, tending to +∞. -/
public def bohrSpacing : Ultrafilter ℝ :=
  u.bind fun i ↦ u.map (fun j ↦ j - (i:ℝ))

private lemma mem_spacing {s : Set ℝ} :
    s ∈ bohrSpacing ↔ ∀ᶠ (i : ℕ) in (u:Filter ℕ), ∀ᶠ (j : ℕ) in (u:Filter ℕ), (j:ℝ)-i ∈ s :=
  Iff.rfl

public lemma spacing_atTop : (bohrSpacing : Filter ℝ) ≤ atTop := by
  intro s hs
  apply mem_spacing.mpr
  filter_upwards with i
  exact (Ultrafilter.of_le density) (density_atTop
    ((tendsto_atTop_add_const_right _ (-(i:ℝ)) tendsto_natCast_atTop_atTop).eventually hs))

public lemma spacing_phase (d t : ℝ) :
    Tendsto (fun r ↦ timeChar t (ofAdd (d*r))) bohrSpacing (𝓝 1) := by
  let p (i : ℕ) := timeChar t (ofAdd (d*i))
  have hm : Metric.sphere 0 1 ∈ u.map p := by
    change ∀ᶠ i in (u:Filter ℕ), p i ∈ _
    simp [p]
  obtain ⟨a,ha,h⟩ := isCompact_iff_ultrafilter_le_nhds.mp (isCompact_sphere _ _)
    (u.map p) (le_principal_iff.mpr hm)
  have hp : Tendsto p u (𝓝 a) := h
  have ha' : a * conj a = 1 := by
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq,
      show ‖a‖ = 1 from by simpa using ha]
  have hq : Tendsto (fun i ↦ a * conj (p i)) u (𝓝 1) := by
    rw [← ha']
    exact tendsto_const_nhds.mul ((Complex.continuous_conj.tendsto _).comp hp)
  intro s hs
  obtain ⟨l,hls,hlo,hl⟩ := mem_nhds_iff.mp hs
  apply mem_spacing.mpr
  filter_upwards [hq.eventually (hlo.mem_nhds hl)] with i hi
  filter_upwards [(hp.mul_const (conj (p i))).eventually (hlo.mem_nhds hi)] with j hj
  apply hls
  simpa [sub_eq_add_neg, mul_add, p, timeChar_inv] using (show p j * conj (p i) ∈ l from hj)

public lemma spacing_diffuse [NullSingletonClass μ] (hd : d ≠ 0) (hf : Integrable f μ) :
    Tendsto (fun r ↦ ∫ t, timeChar t (ofAdd (d*r)) * f t ∂μ) bohrSpacing (𝓝 0) := by
  intro s hs
  apply mem_spacing.mpr
  filter_upwards with i
  apply Ultrafilter.of_le density
  have h := density_diffuse hd (int_phase hf (ofAdd (d*(-(i:ℝ)))))
  simp_rw [← mul_assoc, ← map_mul, ← ofAdd_add, ← mul_add] at h
  exact h hs

public lemma spacing_pure (h : PurePoint μ) (d : ℝ) (hf : Integrable f μ) :
    Tendsto (fun r ↦ ∫ t, timeChar t (ofAdd (d*r)) * f t ∂μ) bohrSpacing
      (𝓝 (∫ t, f t ∂μ)) := by
  rw [← (h.hasSum_integral hf).tsum_eq]
  simp_rw [← (h.hasSum_integral (int_phase hf _)).tsum_eq]
  refine tendsto_tsum_of_dominated_convergence (h.hasSum_integral hf.norm).summable
    (fun t ↦ ?_) ?_
  · simpa using (tendsto_const_nhds (x := μ.real {t})).smul ((spacing_phase d t).mul_const (f t))
  · filter_upwards with r t
    simp [abs_of_nonneg measureReal_nonneg]

public lemma spacing_purePoint [SFinite μ] (hd : d ≠ 0) (hf : Integrable f μ) :
    Tendsto (fun r ↦ ∫ t, timeChar t (ofAdd (d*r)) * f t ∂μ) bohrSpacing
      (𝓝 (∫ t, f t ∂purePoint μ)) := by
  obtain ⟨ν,e,hν⟩ := purePoint_split μ
  rw [← e] at hf
  obtain ⟨hi,hj⟩ := integrable_add_measure.mp hf
  have h := (spacing_pure (purePoint_pure _) d hi).add (spacing_diffuse hd hj)
  rw [add_zero] at h
  refine h.congr fun r ↦ ?_
  rw [← integral_add_measure (int_phase hi _) (int_phase hj _), e]

end OAI.NumberTheory.Langlands.ArithmeticIntersections
