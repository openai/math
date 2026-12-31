module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLTwo
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# L² norms

Lemma API for the ordinary real-valued `norm2`, using square-integrability
(`MemLp _ 2 _`).
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

noncomputable section
set_option autoImplicit false

open MeasureTheory Filter

variable {α E F : Type*} [MeasurableSpace α] {μ : Measure α}

section
variable [Norm E]

theorem norm2_nonneg (μ : Measure α) (f : α → E) : 0 ≤ norm2 μ f :=
  Real.sqrt_nonneg _

theorem norm2_sq (μ : Measure α) (f : α → E) :
    norm2 μ f ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem norm2_congr_ae {f g : α → E} (h : f =ᵐ[μ] g) : norm2 μ f = norm2 μ g :=
  congrArg Real.sqrt (integral_congr_ae <| h.mono fun _ hx => congrArg (fun y => ‖y‖ ^ 2) hx)

end

variable [NormedAddCommGroup E] [NormedAddCommGroup F] {f : α → E} {g : α → F}

/-- Useful also beyond L². Compare `ContinuousOn.integrableOn_compact`. -/
theorem memLp_compact [TopologicalSpace α] [OpensMeasurableSpace α] [T2Space α]
    [IsFiniteMeasureOnCompacts μ] {p : ENNReal} {s : Set α}
    (hs : IsCompact s) (hf : ContinuousOn f s) : MemLp f p (μ.restrict s) := by
  have : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hs.measure_lt_top (μ := μ)⟩
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hf
  exact MemLp.of_bound (hf.aestronglyMeasurable_of_isCompact hs hs.measurableSet) C
    ((ae_restrict_mem hs.measurableSet).mono hC)

theorem norm2_eq_lpNorm (hf : AEStronglyMeasurable f μ) :
    norm2 μ f = lpNorm f 2 μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp) hf]
  simp [norm2, Real.sqrt_eq_rpow]

theorem norm2_int_sq (hf : MemLp f 2 μ) : Integrable (fun x => ‖f x‖ ^ 2) μ :=
  MemLp.integrable_norm_pow (by simpa only [Nat.cast_ofNat]) (by decide)

@[simp] theorem norm2_zero (μ : Measure α) : norm2 μ (0 : α → E) = 0 := by
  simp [norm2]

@[simp] theorem norm2_zero' (μ : Measure α) : norm2 μ (fun _ => (0 : E)) = 0 :=
  norm2_zero μ

@[simp] theorem norm2_norm : norm2 μ (fun x => ‖f x‖) = norm2 μ f := by
  simp only [norm2, norm_norm]

@[simp] theorem norm2_neg : norm2 μ (-f) = norm2 μ f := by
  simp only [norm2, Pi.neg_apply, norm_neg]

@[simp] theorem norm2_neg' : norm2 μ (fun x => -f x) = norm2 μ f := norm2_neg

theorem norm2_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] (c : 𝕜) :
    norm2 μ (fun x => c • f x) = ‖c‖ * norm2 μ f := by
  simp only [norm2, norm_smul, mul_pow, integral_const_mul, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]

theorem norm2_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] (c : 𝕜) :
    norm2 μ (c • f) = ‖c‖ * norm2 μ f :=
  norm2_const_smul c

theorem norm2_mono_ae (hg : MemLp g 2 μ) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) :
    norm2 μ f ≤ norm2 μ g :=
  Real.sqrt_le_sqrt (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (norm2_int_sq hg) (h.mono fun _ hx => pow_le_pow_left₀ (norm_nonneg _) hx 2))

theorem norm2_mono (hg : MemLp g 2 μ) (h : ∀ x, ‖f x‖ ≤ ‖g x‖) :
    norm2 μ f ≤ norm2 μ g :=
  norm2_mono_ae hg (.of_forall h)

theorem norm2_mono_real {g : α → ℝ} (hg : MemLp g 2 μ) (h : ∀ x, ‖f x‖ ≤ g x) :
    norm2 μ f ≤ norm2 μ g :=
  norm2_mono hg fun x => (h x).trans (le_abs_self _)

theorem norm2_le_mul_ae {c : ℝ} (hc : 0 ≤ c) (hg : MemLp g 2 μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ c * ‖g x‖) :
    norm2 μ f ≤ c * norm2 μ g := by
  calc
    _ ≤ norm2 μ (fun x => c • ‖g x‖) :=
      norm2_mono_ae (hg.norm.const_smul c)
        (h.mono fun _ hx => hx.trans (le_abs_self _))
    _ = _ := by rw [norm2_const_smul, norm2_norm, Real.norm_of_nonneg hc]

theorem norm2_le_mul {c : ℝ} (hc : 0 ≤ c) (hg : MemLp g 2 μ)
    (h : ∀ x, ‖f x‖ ≤ c * ‖g x‖) : norm2 μ f ≤ c * norm2 μ g :=
  norm2_le_mul_ae hc hg (.of_forall h)

theorem norm2_add_le {g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    norm2 μ (f + g) ≤ norm2 μ f + norm2 μ g := by
  rw [norm2_eq_lpNorm (hf.add hg).aestronglyMeasurable, norm2_eq_lpNorm hf.aestronglyMeasurable, norm2_eq_lpNorm hg.aestronglyMeasurable]
  exact lpNorm_add_le hf (by norm_num)

theorem norm2_sub_le {g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    norm2 μ (f - g) ≤ norm2 μ f + norm2 μ g := by
  rw [sub_eq_add_neg, ← norm2_neg (f := g)]
  exact norm2_add_le hf hg.neg

theorem norm2_add_le' {g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    norm2 μ (fun x => f x + g x) ≤ norm2 μ f + norm2 μ g :=
  norm2_add_le hf hg

theorem abs_norm2_sub_le {g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |norm2 μ f - norm2 μ g| ≤ norm2 μ (f - g) := by
  apply abs_sub_le_iff.mpr
  constructor
  · simpa only [sub_add_cancel, sub_le_iff_le_add] using norm2_add_le (hf.sub hg) hg
  · rw [← norm2_neg (f := f - g), neg_sub]
    simpa only [sub_add_cancel, sub_le_iff_le_add] using norm2_add_le (hg.sub hf) hf

theorem norm2_sum_le {ι : Type*} {s : Finset ι} {f : ι → α → E}
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    norm2 μ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, norm2 μ (f i) := by
  rw [norm2_eq_lpNorm (memLp_finsetSum' s hf).aestronglyMeasurable]
  exact (lpNorm_sum_le hf (by norm_num)).trans_eq
    (Finset.sum_congr rfl fun i hi => (norm2_eq_lpNorm (hf i hi).aestronglyMeasurable).symm)

theorem norm2_sum_le' {ι : Type*} {s : Finset ι} {f : ι → α → E}
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    norm2 μ (fun x => ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, norm2 μ (f i) := by
  simp_rw [← Finset.sum_apply]
  exact norm2_sum_le hf

theorem norm2_mono_measure {ν : Measure α} (h : ν ≤ μ) (hf : MemLp f 2 μ) :
    norm2 ν f ≤ norm2 μ f :=
  Real.sqrt_le_sqrt (integral_mono_measure h (.of_forall fun _ => sq_nonneg _) (norm2_int_sq hf))

theorem norm2_restrict_le (hf : MemLp f 2 μ) (s : Set α) :
    norm2 (μ.restrict s) f ≤ norm2 μ f :=
  norm2_mono_measure Measure.restrict_le_self hf

theorem norm2_indicator {s : Set α} (hs : MeasurableSet s) :
    norm2 μ (s.indicator f) = norm2 (μ.restrict s) f := by
  unfold norm2
  rw [← integral_indicator hs]
  congr 2
  funext x
  by_cases hx : x ∈ s <;> simp [hx]

theorem integral_norm_mul_le_norm2 (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤ norm2 μ f * norm2 μ g := by
  simpa only [Real.rpow_two, norm2, Real.sqrt_eq_rpow] using
    integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
      (.of_forall fun x => norm_nonneg (f x)) (.of_forall fun x => norm_nonneg (g x))
      (by simpa using hf.norm) (by simpa using hg.norm)

theorem norm_integral_le_norm2_mul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {p : α → G} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (h : ∀ᵐ x ∂μ, ‖p x‖ ≤ ‖f x‖ * ‖g x‖) :
    ‖∫ x, p x ∂μ‖ ≤ norm2 μ f * norm2 μ g :=
  (norm_integral_le_integral_norm _).trans <| (integral_mono_of_nonneg
    (.of_forall fun _ => norm_nonneg _) (hf.norm.integrable_mul hg.norm) h).trans
    (integral_norm_mul_le_norm2 hf hg)

theorem norm2_const (x : E) :
    norm2 μ (fun _ => x) = Real.sqrt (μ.real Set.univ) * ‖x‖ := by
  rw [norm2, integral_const, smul_eq_mul, Real.sqrt_mul measureReal_nonneg,
    Real.sqrt_sq (norm_nonneg _)]

theorem norm2_smul_measure (c : ENNReal) :
    norm2 (c • μ) f = Real.sqrt c.toReal * norm2 μ f := by
  unfold norm2
  rw [integral_smul_measure, smul_eq_mul, Real.sqrt_mul ENNReal.toReal_nonneg]

variable {β : Type*} [MeasurableSpace β] {ν : Measure β}

theorem norm2_map {q : β → α} (hq : AEMeasurable q ν)
    (hf : AEStronglyMeasurable f (ν.map q)) :
    norm2 (ν.map q) f = norm2 ν (fun y => f (q y)) :=
  congrArg Real.sqrt (integral_map hq (hf.norm.pow 2))

theorem norm2_comp {q : β → α} (hq : MeasurePreserving q ν μ)
    (hf : AEStronglyMeasurable f μ) :
    norm2 ν (fun y => f (q y)) = norm2 μ f := by
  rw [← hq.map_eq] at hf ⊢
  exact (norm2_map hq.measurable.aemeasurable hf).symm

variable [SFinite μ] [SFinite ν] {p : α × β → E}

theorem norm2_prod (hp : MemLp p 2 (μ.prod ν)) :
    norm2 (μ.prod ν) p = norm2 μ (fun x => norm2 ν (fun y => p (x, y))) := by
  rw [norm2, integral_prod _ (norm2_int_sq hp), norm2]
  simp_rw [Real.norm_eq_abs, sq_abs, norm2_sq]

/-- Minkowski's integral inequality in a form that allows a supplied
integrable envelope for the fiber norms. -/
theorem norm2_integral_le [NormedSpace ℝ E] {g : α → ℝ} (hg : Integrable g μ)
    (hp : AEStronglyMeasurable p (μ.prod ν))
    (h : ∀ᵐ x ∂μ, MemLp (fun y => p (x, y)) 2 ν ∧ norm2 ν (fun y => p (x, y)) ≤ g x) :
    norm2 ν (fun y => ∫ x, p (x, y) ∂μ) ≤ ∫ x, g x ∂μ := by
  let q y := ∫ x, p (x, y) ∂μ
  have hq : AEStronglyMeasurable q ν := hp.prod_swap.integral_prod_right'
  rcases (norm2_nonneg ν q).eq_or_lt with h0 | h0
  · exact le_trans h0.symm.le (integral_nonneg_of_ae
      (h.mono fun _ hx => (norm2_nonneg ..).trans hx.2))
  have hq2 : MemLp q 2 ν := by
    rw [← integrable_norm_rpow_iff hq (by simp) (by simp)]
    norm_num
    by_contra he
    exact h0.ne (by simp [norm2, integral_undef he])
  let P (z : α × β) := ‖p z‖ * ‖q z.2‖
  have hP : AEStronglyMeasurable P (μ.prod ν) := hp.norm.mul hq.norm.comp_snd
  have hj : ∀ᵐ x ∂μ, (∫ y, P (x, y) ∂ν) ≤ g x * norm2 ν q :=
    h.mono fun _ hx => (integral_norm_mul_le_norm2 hx.1 hq2).trans
      (mul_le_mul_of_nonneg_right hx.2 (norm2_nonneg ..))
  have hP0 z : 0 ≤ P z := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hi : Integrable P (μ.prod ν) := by
    refine (integrable_prod_iff hP).mpr
      ⟨h.mono (fun _ hx => hx.1.norm.integrable_mul hq2.norm), ?_⟩
    simp_rw [Real.norm_of_nonneg (hP0 _)]
    exact (hg.mul_const _).mono' hP.integral_prod_right'
      (hj.mono fun _ hx => (Real.norm_of_nonneg (integral_nonneg fun _ => hP0 _)).le.trans hx)
  apply le_of_mul_le_mul_right _ h0
  calc
    norm2 ν q * norm2 ν q = ∫ y, ‖q y‖ ^ 2 ∂ν := by rw [← sq, norm2_sq]
    _ ≤ ∫ y, ∫ x, P (x, y) ∂μ ∂ν := by
      apply integral_mono (norm2_int_sq hq2) hi.integral_prod_right
      intro y
      change ‖q y‖ ^ 2 ≤ ∫ x, ‖p (x, y)‖ * ‖q y‖ ∂μ
      rw [integral_mul_const, sq]
      exact mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) (norm_nonneg _)
    _ = ∫ x, ∫ y, P (x, y) ∂ν ∂μ := (integral_integral_swap hi).symm
    _ ≤ ∫ x, g x * norm2 ν q ∂μ :=
      integral_mono_ae hi.integral_prod_left (hg.mul_const _) hj
    _ = _ := integral_mul_const _ _

end

open Lean Meta Qq Mathlib.Meta.Positivity StableAttractors in
/-- Positivity for `norm2`. -/
@[positivity norm2 _ _]
meta def evalNorm2 : PositivityExt where
  eval {u α} _ p e :=
    match p with | none => pure .none | some _ => do
    match u, α, e with
    | 0, ~q(ℝ), ~q(@norm2 $_α $_E $_m $_n $μ $f) =>
      assertInstancesCommute
      return .nonnegative q(norm2_nonneg $μ $f)
    | _, _, _ => throwError "expected norm2"

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
