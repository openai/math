module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonEmptyFrameNorm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptySlab

/-!
# `dNorm` calculus

A convenient class of fields for piecewise Sobolev estimates:
`DGood k μ f` means `f` is `CmAt` of order k almost everywhere for the
measure μ, and has finite `dNorm`. Thus e.g. for volume measure on
a compact slab a field can be smooth except across the wall.

The norm sums L² of frame derivatives; equivalently, take L² of
`eNorm`, the pointwise max. Includes basic algebra and estimates for
multiplication by a field with bounded `eNorm`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open Set Filter Matrix
open scoped ContDiff Matrix.Norms.Elementwise Topology

sb_fix_matrix

open MeasureTheory

/-! ### Some L² lemmas -/

section

variable {α β F G : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ ν : Measure α} {ρ : Measure β}

/-- AE continuous implies AE strongly measurable on a second-countable space. -/
lemma aeSM_cont [TopologicalSpace α] [OpensMeasurableSpace α] [SecondCountableTopology α]
    [TopologicalSpace F] [TopologicalSpace.PseudoMetrizableSpace F] {f : α → F}
    (h : ∀ᵐ x ∂μ, ContinuousAt f x) : AEStronglyMeasurable f μ := by
  obtain ⟨t, ht, hm, ht0⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hf : ContinuousOn f tᶜ :=
    fun x hx => (not_not.mp (fun hn => hx (ht (show ¬ ContinuousAt f x from hn))) :
      ContinuousAt f x).continuousWithinAt
  rw [← Measure.restrict_eq_self_of_ae_mem (μ := μ) (s := tᶜ) (by simpa [ae_iff] using ht0)]
  exact hf.aestronglyMeasurable hm.compl

variable [NormedAddCommGroup F] [NormedAddCommGroup G] {f g : α → F}

lemma ltwo_mono {g : α → G} (hg : MemLp g 2 μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) :
    lpNorm f 2 μ ≤ lpNorm g 2 μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    exact ENNReal.toReal_mono hg.eLpNorm_lt_top.ne (eLpNorm_mono_ae hf h)
  · rw [lpNorm_of_not_aestronglyMeasurable hf]
    exact lpNorm_nonneg

lemma ltwo_congr (h : f =ᵐ[μ] g) : lpNorm f 2 μ = lpNorm g 2 μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_congr_ae h]
  · rw [lpNorm_of_not_aestronglyMeasurable hf,
      lpNorm_of_not_aestronglyMeasurable (fun hg => hf (hg.congr h.symm))]

lemma ltwo_comp {f : β → F} {map : α → β} (hf : MemLp f 2 ρ)
    (hm : MeasurePreserving map μ ρ) : lpNorm (f ∘ map) 2 μ = lpNorm f 2 ρ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm,
    eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hm]

lemma ltwo_mono_measure (hf : MemLp f 2 μ) (hle : ν ≤ μ) :
    lpNorm f 2 ν ≤ lpNorm f 2 μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_lt_top.ne (eLpNorm_mono_measure f hle)

/-- The integral estimate uses no measurability assumption on the function. -/
lemma eltwo_integral_add_measure :
    eLpNorm' f 2 (μ + ν) ≤ eLpNorm' f 2 μ + eLpNorm' f 2 ν := by
  simp only [eLpNorm', lintegral_add_measure]
  exact ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)

lemma eltwo_add_measure : eLpNorm f 2 (μ + ν) ≤ eLpNorm f 2 μ + eLpNorm f 2 ν := by
  by_cases hμ : AEStronglyMeasurable f μ
  case neg => simp [eLpNorm_of_not_aestronglyMeasurable hμ]
  by_cases hν : AEStronglyMeasurable f ν
  case neg => simp [eLpNorm_of_not_aestronglyMeasurable hν]
  have norm {ρ : Measure α} (h : AEStronglyMeasurable f ρ) :
      eLpNorm f 2 ρ = eLpNorm' f 2 ρ := by
    simpa using eLpNorm_eq_eLpNorm' (p := 2) (by norm_num) (by simp) h
  rw [norm hμ, norm hν, norm (hμ.add_measure hν)]
  exact eltwo_integral_add_measure

lemma ltwo_add_measure (hμ : MemLp f 2 μ) (hν : MemLp f 2 ν) :
    lpNorm f 2 (μ + ν) ≤ lpNorm f 2 μ + lpNorm f 2 ν := by
  by_cases h : AEStronglyMeasurable f (μ + ν)
  · rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm,
      ← ENNReal.toReal_add hμ.eLpNorm_lt_top.ne hν.eLpNorm_lt_top.ne]
    exact ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hμ.eLpNorm_lt_top,hν.eLpNorm_lt_top⟩).ne eltwo_add_measure
  · rw [lpNorm_of_not_aestronglyMeasurable h]
    exact add_nonneg lpNorm_nonneg lpNorm_nonneg

lemma ltwo_smul [NormedSpace ℝ F] (c : ℝ) :
    lpNorm (c • f) 2 μ = |c| * lpNorm f 2 μ := by
  rw [lpNorm_const_smul]
  rfl

end

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

structure DGood (k : ℕ) (μ : Measure ESU) (f : ESU → E) : Prop where
  cm : ∀ᵐ x ∂μ, CmAt ESU k f x
  fits : dFits k μ f

variable {f f' : ESU → E} {g : ESU → F} {μ ν : Measure ESU}
  {k l : ℕ} {is : List (Fin 4)} {C : ℝ}

lemma aeSM_Ederivs (hf : ∀ᵐ x ∂μ, CmAt ESU k f x) (hi : is.length ≤ k) :
    AEStronglyMeasurable (Ederivs is f) μ :=
  aeSM_cont <| hf.mono fun _ h => (h.frDs ESU.isDFrame is
    (by simpa using hi : (0 : ℕ∞ω) + is.length ≤ k)).continuousAt

lemma aeSM_eNorm (hf : ∀ᵐ x ∂μ, CmAt ESU k f x) :
    AEStronglyMeasurable (eNorm k f) μ :=
  aeSM_cont <| hf.mono fun _ h => h.continuousAt_frNorm ESU.isDFrame

/-! ### Comparison -/

lemma dNorm_le_of_ae_bound {B : ESU → ℝ} (hb : MemLp B 2 μ)
    (h : ∀ᵐ x ∂μ, eNorm k f x ≤ B x) :
    dNorm k μ f ≤ (frameWords k).card * lpNorm B 2 μ := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun _ hi => ltwo_mono hb <| h.mono fun _ hx =>
    (norm_frDs_le_frNorm (mem_frameWords.mp hi)).trans (hx.trans (le_abs_self _))

namespace DGood

lemma of_bound (hf : ∀ᵐ x ∂μ, CmAt ESU k f x)
    {B : ESU → ℝ} (hb : MemLp B 2 μ) (h : ∀ᵐ x ∂μ, eNorm k f x ≤ B x) :
    DGood k μ f :=
  ⟨hf, fun _ hi => hb.mono' (aeSM_Ederivs hf hi) <| h.mono fun _ hx =>
    (norm_frDs_le_frNorm hi).trans hx⟩

private lemma ltwo_eNorm_aux (hf : DGood k μ f) :
    MemLp (eNorm k f) 2 μ ∧ lpNorm (eNorm k f) 2 μ ≤ dNorm k μ f := by
  let F (i : List (Fin 4)) (x : ESU) := ‖Ederivs i f x‖
  have hF : ∀ i ∈ frameWords k, MemLp (F i) 2 μ :=
    fun i hi => (hf.fits i (mem_frameWords.mp hi)).norm
  let S := ∑ i ∈ frameWords k, F i
  have hS : MemLp S 2 μ := by
    rw [show S = (fun x => ∑ i ∈ frameWords k, F i x) from funext fun _ => Finset.sum_apply ..]
    exact memLp_finsetSum _ hF
  have he : ∀ᵐ x ∂μ, ‖eNorm k f x‖ ≤ ‖S x‖ :=
    Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg frNorm_nonneg]
      refine le_trans ?_ (le_abs_self (S x))
      unfold S
      rw [Finset.sum_apply]
      exact frNorm_le_iff.mpr fun i hi => Finset.single_le_sum (f := fun i => F i x)
        (fun _ _ => norm_nonneg _) (mem_frameWords.mpr hi)
  refine ⟨hS.of_le (aeSM_eNorm hf.cm) he, (ltwo_mono hS he).trans
    ((lpNorm_sum_le hF (by norm_num)).trans ?_)⟩
  exact Finset.sum_le_sum fun _ hi => (lpNorm_norm (hf.fits _ (mem_frameWords.mp hi)).aestronglyMeasurable 2).le

lemma mem_eNorm (hf : DGood k μ f) : MemLp (eNorm k f) 2 μ :=
  hf.ltwo_eNorm_aux.1

lemma ltwo_eNorm (hf : DGood k μ f) : lpNorm (eNorm k f) 2 μ ≤ dNorm k μ f :=
  hf.ltwo_eNorm_aux.2

lemma dNorm_le (hf : DGood k μ f) :
    dNorm k μ f ≤ (frameWords k).card * lpNorm (eNorm k f) 2 μ :=
  dNorm_le_of_ae_bound hf.mem_eNorm (Eventually.of_forall fun _ => le_rfl)

lemma mem (hf : DGood k μ f) : MemLp f 2 μ := hf.fits [] k.zero_le

lemma iff_eNorm : DGood k μ f ↔
    (∀ᵐ x ∂μ, CmAt ESU k f x) ∧ MemLp (eNorm k f) 2 μ :=
  ⟨fun h => ⟨h.cm,h.mem_eNorm⟩, fun h =>
    of_bound h.1 h.2 (Eventually.of_forall fun _ => le_rfl)⟩

lemma compare {B : ESU → ℝ} {cost : ℝ}
    (hf : ∀ᵐ x ∂μ, CmAt ESU k f x) (hC : 0 ≤ C)
    (hb : MemLp B 2 μ) (hcost : lpNorm B 2 μ ≤ cost)
    (h : ∀ᵐ x ∂μ, eNorm k f x ≤ C * B x) :
    DGood k μ f ∧ dNorm k μ f ≤ (frameWords k).card * C * cost := by
  have hc := hb.const_smul C
  refine ⟨of_bound hf hc h, (dNorm_le_of_ae_bound hc h).trans ?_⟩
  rw [ltwo_smul, abs_of_nonneg hC, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcost hC) (Nat.cast_nonneg _)

lemma of_eNorm_le (hf : DGood k μ f) (hg : ∀ᵐ x ∂μ, CmAt ESU l g x) (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂μ, eNorm l g x ≤ C * eNorm k f x) :
    DGood l μ g ∧ dNorm l μ g ≤ (frameWords l).card * C * dNorm k μ f :=
  compare hg hC hf.mem_eNorm hf.ltwo_eNorm h

lemma of_le (hf : DGood k μ f) (hl : l ≤ k) : DGood l μ f :=
  ⟨hf.cm.mono (fun _ h => h.of_le (Nat.cast_le.mpr hl)), fun _ hi => hf.fits _ (hi.trans hl)⟩

lemma mono_measure (hf : DGood k μ f) (hle : ν ≤ μ) : DGood k ν f :=
  ⟨hf.cm.filter_mono (ae_mono hle), fun _ hi => (hf.fits _ hi).mono_measure hle⟩

lemma dNorm_mono_measure (hf : DGood k μ f) (hle : ν ≤ μ) :
    dNorm k ν f ≤ dNorm k μ f :=
  Finset.sum_le_sum fun _ hi => ltwo_mono_measure (hf.fits _ (mem_frameWords.mp hi)) hle

lemma add_measure (hf : DGood k μ f) (hg : DGood k ν f) : DGood k (μ+ν) f := by
  have hc := ae_add_measure_iff.mpr ⟨hf.cm,hg.cm⟩
  exact ⟨hc, fun i hi => (eltwo_add_measure.trans_lt
    (ENNReal.add_lt_top.mpr ⟨(hf.fits i hi).eLpNorm_lt_top,(hg.fits i hi).eLpNorm_lt_top⟩))⟩

lemma dNorm_add_measure (hf : DGood k μ f) (hg : DGood k ν f) :
    dNorm k (μ+ν) f ≤ dNorm k μ f + dNorm k ν f := by
  unfold dNorm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ hi => ltwo_add_measure (hf.fits _ (mem_frameWords.mp hi))
    (hg.fits _ (mem_frameWords.mp hi))

lemma congr (hf : DGood k μ f) (h : ∀ᵐ x ∂μ, f' =ᶠ[𝓝 x] f) : DGood k μ f' :=
  ⟨(hf.cm.and h).mono (fun _ hx => hx.1.congr_of_eventuallyEq hx.2),
   fun _ hi => (hf.fits _ hi).ae_eq (h.mono fun _ he => frDs_congr _ _ he.symm)⟩

end DGood

lemma dNorm_congr (h : ∀ᵐ x ∂μ, f =ᶠ[𝓝 x] f') :
    dNorm k μ f = dNorm k μ f' :=
  Finset.sum_congr rfl fun _ _ => ltwo_congr (h.mono fun _ he => frDs_congr _ _ he)

lemma dNorm_order (h : l ≤ k) : dNorm l μ f ≤ dNorm k μ f :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hi => mem_frameWords.mpr ((mem_frameWords.mp hi).trans h))
    (fun _ _ _ => lpNorm_nonneg)

/-! ### Algebra -/

section
variable {m n : ℕ} {M : Mfd m} (fr : M → Mat m n) {f : M → E}
variable {R : Type*} [DivisionSemiring R] [Module R E] [SMulCommClass ℝ R E] [ContinuousConstSMul R E]

lemma frD_smul_field (i : Fin n) (c : R) : frD M fr i (c • f) = c • frD M fr i f := by
  funext x
  have e : mderiv M (c • f) x = c • mderiv M f x := by
    unfold mderiv
    exact congrFun (fderiv_const_smul_field (f := f ∘ _) c) _
  rw [frD, e]; rfl

lemma frDs_smul_field (is : List (Fin n)) (c : R) :
    frDs M fr is (c • f) = c • frDs M fr is f := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [frDs_cons, frDs_cons, ih, frD_smul_field]

end

lemma dNorm_const_smul (c : ℝ) :
    dNorm k μ (fun x => c • f x) = |c| * dNorm k μ f := by
  unfold dNorm Ederivs
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change lpNorm (frDs ESU ESU.frame i (c • f)) _ _ = _
  rw [frDs_smul_field, ltwo_smul]

namespace DGood

lemma zero : DGood k μ (fun _ => (0:E)) :=
  of_bound (Eventually.of_forall fun _ => cmAt_const) MemLp.zero
    (Eventually.of_forall fun _ => frNorm_zero_fun.le)

lemma ae_add (hf : DGood k μ f) (hg : DGood k μ f') (hi : is.length ≤ k) :
    Ederivs is (fun x => f x + f' x) =ᵐ[μ] Ederivs is f + Ederivs is f' :=
  ((hf.of_le hi).cm.and (hg.of_le hi).cm).mono
    fun _ h => ESU.isDFrame.frDs_add is h.1 h.2

lemma add (hf : DGood k μ f) (hg : DGood k μ f') :
    DGood k μ (fun x => f x + f' x) :=
  ⟨(hf.cm.and hg.cm).mono (fun _ h => h.1.add h.2),
   fun _ hi => ((hf.fits _ hi).add (hg.fits _ hi)).ae_eq (hf.ae_add hg hi).symm⟩

lemma dNorm_add (hf : DGood k μ f) (hg : DGood k μ f') :
    dNorm k μ (fun x => f x + f' x) ≤ dNorm k μ f + dNorm k μ f' := by
  unfold dNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [ltwo_congr (hf.ae_add hg (mem_frameWords.mp hi))]
  exact lpNorm_add_le (hf.fits i (mem_frameWords.mp hi)) (by norm_num)

lemma ae_sub (hf : DGood k μ f) (hg : DGood k μ f') (hi : is.length ≤ k) :
    Ederivs is (fun x => f x - f' x) =ᵐ[μ] Ederivs is f - Ederivs is f' :=
  ((hf.of_le hi).cm.and (hg.of_le hi).cm).mono
    fun _ h => ESU.isDFrame.frDs_sub is h.1 h.2

lemma sub (hf : DGood k μ f) (hg : DGood k μ f') :
    DGood k μ (fun x => f x - f' x) :=
  ⟨(hf.cm.and hg.cm).mono (fun _ h => h.1.sub h.2),
   fun _ hi => ((hf.fits _ hi).sub (hg.fits _ hi)).ae_eq (hf.ae_sub hg hi).symm⟩

lemma dNorm_sub (hf : DGood k μ f) (hg : DGood k μ f') :
    dNorm k μ (fun x => f x - f' x) ≤ dNorm k μ f + dNorm k μ f' := by
  unfold dNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [ltwo_congr (hf.ae_sub hg (mem_frameWords.mp hi))]
  exact lpNorm_sub_le (hf.fits i (mem_frameWords.mp hi)) (by norm_num)

lemma const_smul (hf : DGood k μ f) (c : ℝ) :
    DGood k μ (fun x => c • f x) := by
  refine ⟨hf.cm.mono (fun _ h => cmAt_const.smul h), fun i hi => ?_⟩
  change MemLp (frDs ESU ESU.frame i (c • f)) _ _
  rw [frDs_smul_field]
  exact (hf.fits i hi).const_smul c

lemma ae_clm (hf : DGood k μ f) (L : E →L[ℝ] F) (hi : is.length ≤ k) :
    Ederivs is (fun x => L (f x)) =ᵐ[μ] L ∘ Ederivs is f :=
  (hf.of_le hi).cm.mono fun _ h => ESU.isDFrame.frDs_clm is h L

lemma clm (hf : DGood k μ f) (L : E →L[ℝ] F) :
    DGood k μ (fun x => L (f x)) :=
  (hf.of_eNorm_le (hf.cm.mono fun _ h => h.postcomp L.contDiff.contDiffAt) (norm_nonneg L)
    (hf.cm.mono fun _ h => ESU.isDFrame.frNorm_clm h L)).1

lemma dNorm_clm (hf : DGood k μ f) (L : E →L[ℝ] F) :
    dNorm k μ (fun x => L (f x)) ≤ ‖L‖ * dNorm k μ f := by
  unfold dNorm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have h : lpNorm (‖L‖ • Ederivs i f) 2 μ = _ := ltwo_smul ‖L‖
  rw [abs_of_nonneg (norm_nonneg _)] at h
  rw [ltwo_congr (hf.ae_clm L (mem_frameWords.mp hi)), ← h]
  refine ltwo_mono ((hf.fits _ (mem_frameWords.mp hi)).const_smul _) <|
    Eventually.of_forall fun x => ?_
  rw [Pi.smul_apply, norm_smul, norm_norm]
  exact L.le_opNorm _

lemma clm_apply {L : ESU → E →L[ℝ] F} (hf : DGood k μ f)
    (hL : ∀ᵐ x ∂μ, CmAt ESU k L x) (hC : 0 ≤ C)
    (hb : ∀ᵐ x ∂μ, eNorm k L x ≤ C) :
    DGood k μ (fun x => L x (f x)) ∧
    dNorm k μ (fun x => L x (f x)) ≤ (frameWords k).card * (2^k*C) * dNorm k μ f := by
  apply hf.of_eNorm_le ((hL.and hf.cm).mono fun _ h => h.1.clm_apply h.2) (by positivity)
  filter_upwards [hL, hf.cm, hb] with x hl hx h
  exact (ESU.isDFrame.frNorm_clm_apply hl hx).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) frNorm_nonneg)

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {a : ESU → R}

lemma smul [Module R E] [IsBoundedSMul R E] [IsScalarTower ℝ R E]
    (hf : DGood k μ f)
    (ha : ∀ᵐ x ∂μ, CmAt ESU k a x) (hC : 0 ≤ C)
    (hb : ∀ᵐ x ∂μ, eNorm k a x ≤ C) :
    DGood k μ (fun x => a x • f x) ∧
    dNorm k μ (fun x => a x • f x) ≤ (frameWords k).card * (2^k*C) * dNorm k μ f := by
  apply hf.of_eNorm_le ((ha.and hf.cm).mono fun _ h => h.1.smul h.2) (by positivity)
  filter_upwards [ha, hf.cm, hb] with x ha hx h
  exact (ESU.isDFrame.frNorm_smul ha hx).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) frNorm_nonneg)

lemma mul {f : ESU → R} (hf : DGood k μ f)
    (ha : ∀ᵐ x ∂μ, CmAt ESU k a x) (hC : 0 ≤ C)
    (hb : ∀ᵐ x ∂μ, eNorm k a x ≤ C) :
    DGood k μ (fun x => a x * f x) ∧
    dNorm k μ (fun x => a x * f x) ≤ (frameWords k).card * (2^k*C) * dNorm k μ f :=
  hf.smul ha hC hb

lemma eds (hf : DGood k μ f) (hi : l + is.length ≤ k) :
    DGood l μ (Ederivs is f) :=
  ⟨hf.cm.mono fun _ h => h.frDs ESU.isDFrame is (by exact_mod_cast hi),
   fun js hj => by
     unfold Ederivs
     rw [← frDs_append]
     exact hf.fits _ (by simpa only [List.length_append] using (Nat.add_le_add_right hj _).trans hi)⟩

end DGood

lemma dNorm_eds (hi : l + is.length ≤ k) :
    dNorm l μ (Ederivs is f) ≤ dNorm k μ f := by
  let e : List (Fin 4) ↪ List (Fin 4) := ⟨(· ++ is), fun _ _ => List.append_cancel_right⟩
  have hs : (frameWords l).map e ⊆ frameWords k := by
    intro i hi'
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi'
    apply mem_frameWords.mpr
    change (j ++ is).length ≤ k
    rw [List.length_append]
    exact (Nat.add_le_add_right (mem_frameWords.mp hj) _).trans hi
  unfold dNorm
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => lpNorm_nonneg))
  rw [Finset.sum_map]
  simp only [Ederivs, ← frDs_append]
  exact le_rfl

/-! ### Slabs and their measures -/

namespace SlabLaw

lemma area_wall : area3 {q | S3.z q = 0} = 0 := by
  let V0 := LinearMap.ker (LinearMap.proj (3 : Fin 4) : V 4 →ₗ[ℝ] ℝ)
  have h : V0 ≠ ⊤ := by
    intro he
    have : oneQ ∈ V0 := by rw [he]; trivial
    exact one_ne_zero (this : (1:ℝ)=0)
  rw [sph.area_apply]
  exact measure_mono_null (by rintro _ ⟨q,hq,rfl⟩; exact hq) (Round.area_submodule h)

lemma prob_wall : prob3 {q | S3.z q = 0} = 0 := by
  rw [prob3, sph.prob, Measure.smul_apply, area_wall, smul_zero]

lemma vol_wall : volESU {p | ESU.z p = 0} = 0 := by
  rw [show {p | ESU.z p = 0} = univ ×ˢ {q | S3.z q = 0} from
    Set.ext fun _ => ⟨fun h => ⟨trivial,h⟩, fun h => h.2⟩,
    volESU, Measure.prod_prod, area_wall, mul_zero]

variable {I : Set ℝ}

lemma ms_slab (hI : MeasurableSet I) : MeasurableSet (Slab I) :=
  measurable_fst hI

lemma compact_slab (hI : IsCompact I) : IsCompact (Slab I) := by
  have he : Slab I = I ×ˢ univ :=
    Set.ext fun _ => ⟨fun h => ⟨h,trivial⟩, fun h => h.1⟩
  rw [he]; exact hI.prod isCompact_univ

lemma continuous_z : Continuous ESU.z := (ESU.cm_z (k := 0)).continuous

lemma closed_half : IsClosed ESU.half := isClosed_le continuous_const continuous_z

lemma ms_half (hI : MeasurableSet I) : MeasurableSet (iSlab I) :=
  (ms_slab hI).inter closed_half.measurableSet

lemma compact_half (hI : IsCompact I) : IsCompact (iSlab I) :=
  (compact_slab hI).inter_right closed_half

lemma mp_mirror : MeasurePreserving ESU.mirror volESU volESU :=
  (MeasurePreserving.id volume).prod S3.area_mp_mirror

lemma mp_mirror_slab (hI : MeasurableSet I) :
    MeasurePreserving ESU.mirror (slabVol I) (slabVol I) :=
  mp_mirror.restrict_preimage (ms_slab hI)

lemma mp_mirror_half (hI : MeasurableSet I) :
    MeasurePreserving ESU.mirror (volESU.restrict (iSlabD I)) (iSlabVol I) := by
  have he : iSlabD I = ESU.mirror ⁻¹' iSlab I := by
    ext p
    change p.1 ∈ I ∧ ESU.z p ≤ 0 ↔ p.1 ∈ I ∧ 0 ≤ ESU.z (ESU.mirror p)
    rw [ESU.z_mirror, neg_nonneg]
  rw [he]; exact mp_mirror.restrict_preimage (ms_half hI)

lemma ms_d (hI : MeasurableSet I) : MeasurableSet (iSlabD I) :=
  (ms_slab hI).inter (isClosed_le continuous_z continuous_const).measurableSet

lemma split (hI : MeasurableSet I) :
    slabVol I = iSlabVol I + volESU.restrict (iSlabD I) := by
  have he : Slab I = iSlab I ∪ iSlabD I := by
    ext p
    change _ ↔ (_ ∧ 0 ≤ ESU.z p) ∨ (_ ∧ ESU.z p ≤ 0)
    rw [← and_or_left, and_iff_left (le_total ..)]
  rw [slabVol, he]
  apply Measure.restrict_union₀ _ (ms_d hI).nullMeasurableSet
  exact measure_mono_null (fun _ hp => le_antisymm hp.2.2 hp.1.2) vol_wall

lemma ae_pos (hI : MeasurableSet I) : ∀ᵐ p ∂iSlabVol I, 0 < ESU.z p := by
  have h : ∀ᵐ p ∂volESU, ESU.z p ≠ 0 := by simpa [ae_iff] using vol_wall
  unfold iSlabVol
  filter_upwards [ae_restrict_mem (ms_half hI), ae_restrict_of_ae h] with p hp hne
  exact lt_of_le_of_ne hp.2 hne.symm

lemma ae_neg (hI : MeasurableSet I) : ∀ᵐ p ∂volESU.restrict (iSlabD I), ESU.z p < 0 := by
  have h := (mp_mirror_half hI).quasiMeasurePreserving.ae (ae_pos hI)
  simpa only [ESU.z_mirror, neg_pos] using h

end SlabLaw

open SlabLaw

variable {I : Set ℝ}

lemma DGood.of_compact {s : Set ESU} (hs : IsCompact s) (hf : ∀ x ∈ s, CmAt ESU k f x) :
    DGood k (volESU.restrict s) f := by
  have : IsFiniteMeasure (volESU.restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hs.measure_lt_top⟩
  exact of_bound ((ae_restrict_mem hs.measurableSet).mono hf)
    (memLp_const (eSup k f s)) <| (ae_restrict_mem hs.measurableSet).mono
      fun _ hx => ESU.isDFrame.frNorm_le_frSup hs hf hx

lemma DGood.of_slab (hI : IsCompact I) (hf : ∀ x ∈ Slab I, CmAt ESU k f x) :
    DGood k (slabVol I) f :=
  of_compact (compact_slab hI) hf

lemma DGood.of_iSlab (hI : IsCompact I) (hf : ∀ x ∈ iSlab I, CmAt ESU k f x) :
    DGood k (iSlabVol I) f :=
  of_compact (compact_half hI) hf

/-! ### Composition, uniform estimates -/

lemma exists_dNorm_comp (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) {P : ESU → ESU} (hP : Cd ESU ESU k P)
    (hs : ∀ a z, P (ESU.shift a z) = ESU.shift a (P z)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ ν}, MeasurePreserving P μ ν →
      ∀ {f : ESU → E}, DGood k ν f →
        DGood k μ (f ∘ P) ∧ dNorm k μ (f ∘ P) ≤ C * dNorm k ν f := by
  obtain ⟨C,hC,hb⟩ := ESU.isCylFrame.exists_frNorm_comp ESU.isCylFrame E (P := P) (k := k)
    isCompact_univ (fun _ _ => hP _) hs
  refine ⟨max 1 ((frameWords k).card * C), lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  intro μ ν hm f hf
  have ha := hm.quasiMeasurePreserving.ae hf.cm
  obtain ⟨hg,hle⟩ := DGood.compare (ha.mono fun x hx => hx.comp x (hP x)) hC.le
    (hf.mem_eNorm.comp_measurePreserving hm)
    ((ltwo_comp hf.mem_eNorm hm).le.trans hf.ltwo_eNorm)
    (ha.mono fun x hx => hb x trivial f hx)
  exact ⟨hg, hle.trans (mul_le_mul_of_nonneg_right (le_max_right ..) dNorm_nonneg)⟩

lemma exists_dNorm_stationary_clm (k : ℕ) {L : S3 → E →L[ℝ] F} (hL : Cm S3 k L) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : Measure ESU} {f : ESU → E}, DGood k μ f →
      DGood k μ (fun p => L p.2 (f p)) ∧
      dNorm k μ (fun p => L p.2 (f p)) ≤ C * dNorm k μ f := by
  let A : ESU → E →L[ℝ] F := fun p => L p.2
  have hA : Cm ESU k A := hL.comp (cd_snd S3.reg)
  obtain ⟨C,hC,hb⟩ := ESU.isCylFrame.frNorm_bound_stationary (k := k) (f := A)
    isCompact_univ (fun _ _ => hA _) (fun _ _ => rfl)
  refine ⟨max 1 ((frameWords k).card * (2^k*C)), lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  intro μ f hf
  obtain ⟨hg,hle⟩ := hf.clm_apply (Eventually.of_forall hA) hC
    (Eventually.of_forall fun x => hb x trivial)
  exact ⟨hg, hle.trans (mul_le_mul_of_nonneg_right (le_max_right ..) dNorm_nonneg)⟩

/-! ### Stationary multipliers in finite dimension -/

open Module in
lemma cmAt_of_apply_CLM {m : ℕ} {M : Mfd m} {n : ℕ∞ω} {x : M}
    [FiniteDimensional ℝ E] {L : M → E →L[ℝ] F}
    (h : ∀ v, CmAt M n (fun x => L x v) x) :
    CmAt M n L x := by
  -- As in Mathlib `contDiffOn_clm_apply`, use finite coordinates of CLMs.
  let ι := Fin (finrank ℝ E)
  let A : E ≃L[ℝ] (ι → ℝ) := ContinuousLinearEquiv.ofFinrankEq (finrank_fin_fun ℝ).symm
  let B : (E →L[ℝ] F) ≃L[ℝ] (ι → F) :=
    (A.arrowCongr (.refl ℝ F)).trans (.piRing ι)
  have hb : CmAt M n (B ∘ L) x :=
    cmAt_pi.mpr fun i => h (A.symm (Pi.single i 1))
  have he : B.symm ∘ (B ∘ L) = L := funext fun _ => B.symm_apply_apply _
  exact he ▸ hb.postcomp B.symm.contDiff.contDiffAt

variable [FiniteDimensional ℝ E]

lemma exists_dNorm_stationary (k : ℕ) {L : S3 → E → F}
    (hd : ∀ v, Cm S3 k (fun q => L q v)) (hl : ∀ q, IsLinearMap ℝ (L q)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : Measure ESU} {f : ESU → E}, DGood k μ f →
      DGood k μ (fun p => L p.2 (f p)) ∧
      dNorm k μ (fun p => L p.2 (f p)) ≤ C * dNorm k μ f := by
  let L' (q : S3) : E →L[ℝ] F := LinearMap.toContinuousLinearMap ((hl q).mk' _)
  have hd' : Cm S3 k L' := fun q => cmAt_of_apply_CLM fun v => hd v q
  exact exists_dNorm_stationary_clm k hd'

/-! ### Reflection

`dNorm_doubled` estimates any doubling operation of the form `Reflection.doubled`
(the equality hypothesis is then `fun _ => rfl`).
-/

lemma dNorm_two_faces (k : ℕ) {L T : S3 → E → F}
    (hL : ∀ v, Cm S3 k (fun q => L q v)) (hLl : ∀ q, IsLinearMap ℝ (L q))
    (hT : ∀ v, Cm S3 k (fun q => T q v)) (hTl : ∀ q, IsLinearMap ℝ (T q)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Set ℝ}, MeasurableSet I →
      ∀ {f : ESU → E}, DGood k (iSlabVol I) f →
      ∀ {g : ESU → F},
        (∀ p, 0 < ESU.z p → g p = L p.2 (f p)) →
        (∀ p, ESU.z p < 0 → g p = T p.2 (f (ESU.mirror p))) →
        DGood k (slabVol I) g ∧ dNorm k (slabVol I) g ≤ C * dNorm k (iSlabVol I) f := by
  obtain ⟨C,hC,hc⟩ := exists_dNorm_stationary k hL hLl
  obtain ⟨D,hD,hd⟩ := exists_dNorm_stationary k hT hTl
  obtain ⟨M,hM,hm⟩ := exists_dNorm_comp E k ESU.cd_mirror (fun _ _ => rfl)
  refine ⟨C + D*M, by positivity, ?_⟩
  intro I hI f hf g hgl hgt
  have h1 : ∀ᵐ p ∂iSlabVol I, g =ᶠ[𝓝 p] fun p => L p.2 (f p) := by
    filter_upwards [ae_pos hI] with p hp
    exact (continuous_z.continuousAt.eventually (lt_mem_nhds hp)).mono hgl
  have h2 : ∀ᵐ p ∂volESU.restrict (iSlabD I),
      g =ᶠ[𝓝 p] fun p => T p.2 ((f ∘ ESU.mirror) p) := by
    filter_upwards [ae_neg hI] with p hp
    exact (continuous_z.continuousAt.eventually (gt_mem_nhds hp)).mono hgt
  obtain ⟨gl,le1⟩ := hc hf
  obtain ⟨gm,le2⟩ := hm (mp_mirror_half hI) hf
  obtain ⟨gt,le3⟩ := hd gm
  have g1 := gl.congr h1
  have g2 := gt.congr h2
  rw [SlabLaw.split hI]
  refine ⟨g1.add_measure g2, (g1.dNorm_add_measure g2).trans ?_⟩
  rw [dNorm_congr h1, dNorm_congr h2, add_mul, mul_assoc]
  exact add_le_add le1 (le3.trans (mul_le_mul_of_nonneg_left le2 hD.le))

lemma dNorm_doubled (k : ℕ) {T : S3 → E → E}
    (hT : ∀ v, Cm S3 k (fun q => T q v)) (hTl : ∀ q, IsLinearMap ℝ (T q)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Set ℝ}, MeasurableSet I →
      ∀ {f : ESU → E}, DGood k (iSlabVol I) f →
      ∀ {g : ESU → E},
        (∀ p, g p = if 0 ≤ ESU.z p then f p else T p.2 (f (ESU.mirror p))) →
        DGood k (slabVol I) g ∧ dNorm k (slabVol I) g ≤ C * dNorm k (iSlabVol I) f := by
  obtain ⟨C,hC,h⟩ := dNorm_two_faces k (L := fun _ x => x) (fun _ _ => cmAt_const)
    (fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩) hT hTl
  refine ⟨C,hC, ?_⟩
  intro I hI f hf g hg
  exact h hI hf (fun p hp => (hg p).trans (ite_eq_left hp.le))
    (fun p hp => (hg p).trans (ite_eq_right (not_le_of_gt hp)))

/-! ### Thickness -/

namespace SlabLaw

open S3 in
lemma closure_pos : closure {q | 0 < z q} = {q | 0 ≤ z q} := by
  refine le_antisymm (closure_minimal (fun q h => (show 0 ≤ S3.z q from le_of_lt h))
    (isClosed_le continuous_const (cm_z (k := 0)).continuous)) ?_
  intro q h
  have hc : chi q ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr h
  have h' : chi q < Real.pi := hc.trans_lt (half_lt_self Real.pi_pos)
  let f (r : ℝ) := exp (r • log q)
  have hf : Continuous f :=
    (cd_exp (k := 0)).continuous.comp (continuous_id.smul continuous_const)
  have h1 : f 1 = q := by unfold f; rw [one_smul, exp_log h']
  have hm : MapsTo f (Ioo 0 1) {q | 0 < z q} := by
    intro r hr
    change 0 < Real.cos (rad (r • log q))
    apply Real.cos_pos_of_mem_Ioo
    refine ⟨(neg_neg_of_pos Real.pi_div_two_pos).trans_le (rad_nonneg _), ?_⟩
    rw [rad_smul, abs_of_pos hr.1, rad_log h']
    exact (mul_le_mul_of_nonneg_left hc hr.1.le).trans_lt
      (mul_lt_of_lt_one_left Real.pi_div_two_pos hr.2)
  rw [← h1]
  apply hm.closure hf
  rw [closure_Ioo zero_ne_one]
  exact right_mem_Icc.mpr zero_le_one

lemma closure_phys : closure ESU.phys = ESU.half := by
  have he : ESU.phys = (univ : Set ℝ) ×ˢ {q | 0 < S3.z q} :=
    Set.ext fun _ => ⟨fun h => ⟨trivial,h⟩, fun h => h.2⟩
  rw [he, closure_prod_eq, closure_univ, closure_pos]
  exact Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨trivial,h⟩⟩

lemma thick_iSlab (hI : I ⊆ closure (interior I)) :
    iSlab I ⊆ closure (interior (iSlab I)) := by
  change I ×ˢ {q | 0 ≤ S3.z q} ⊆ closure (interior (I ×ˢ {q | 0 ≤ S3.z q}))
  rw [interior_prod_eq, closure_prod_eq]
  refine Set.prod_mono hI (closure_pos.ge.trans (closure_mono ?_))
  exact interior_maximal (fun q h => (show 0 ≤ S3.z q from le_of_lt h))
    (isOpen_lt continuous_const (S3.cm_z (k := 0)).continuous)

end SlabLaw

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
