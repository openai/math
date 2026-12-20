module

public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C07.Trial.ProbabilityProof

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {E F : Type*}

/-- Bounded RV, stated with an a.e. compact range constraint. -/
structure BRV (μ : Measure α) [TopologicalSpace E] (f : α → E) : Prop where
  meas : StronglyMeasurable f
  compact : ∃ K, IsCompact K ∧ ∀ᵐ x ∂μ, f x ∈ K

namespace BRV

section

variable [TopologicalSpace E] [TopologicalSpace F] {f : α → E}

lemma const (c : E) : BRV μ (fun _ ↦ c) :=
  ⟨stronglyMeasurable_const, {c}, isCompact_singleton, .of_forall (fun _ ↦ rfl)⟩

lemma map (hf : BRV μ f) {g : E → F} (hg : Continuous g) : BRV μ (fun x ↦ g (f x)) := by
  obtain ⟨K,hK,h⟩ := hf.compact
  exact ⟨hg.comp_stronglyMeasurable hf.meas, _, hK.image hg, h.mono fun _ ↦ mem_image_of_mem _⟩

lemma prod (hf : BRV μ f) {g : α → F} (hg : BRV μ g) : BRV μ (fun x ↦ (f x, g x)) := by
  obtain ⟨K,hK,h⟩ := hf.compact
  obtain ⟨L,hL,h'⟩ := hg.compact
  exact ⟨hf.meas.prodMk hg.meas, _, hK.prod hL, h.and h'⟩

end

section

variable [NormedAddCommGroup E] {f : α → E}

lemma bound (hf : BRV μ f) : ∃ C, ∀ᵐ x ∂μ, ‖f x‖ ≤ C := by
  obtain ⟨K,hK,h⟩ := hf.compact
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  exact ⟨C, h.mono fun _ ↦ hC _⟩

lemma of_bound [ProperSpace E] (hf : StronglyMeasurable f)
    (hb : ∃ C, ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : BRV μ f := by
  obtain ⟨C,h⟩ := hb
  exact ⟨hf, _, isCompact_closedBall 0 C, h.mono fun _ ↦ mem_closedBall_zero_iff.mpr⟩

lemma int [IsFiniteMeasure μ] (hf : BRV μ f) : Integrable f μ :=
  let ⟨_, h⟩ := hf.bound
  .of_bound hf.meas.aestronglyMeasurable _ h

lemma two [IsFiniteMeasure μ] (hf : BRV μ f) : MemLp f 2 μ :=
  let ⟨_, h⟩ := hf.bound
  .of_bound hf.meas.aestronglyMeasurable _ h

lemma add (hf : BRV μ f) {g : α → E} (hg : BRV μ g) : BRV μ (fun x ↦ f x + g x) :=
  (hf.prod hg).map continuous_add

lemma sub (hf : BRV μ f) {g : α → E} (hg : BRV μ g) : BRV μ (fun x ↦ f x - g x) :=
  (hf.prod hg).map continuous_sub

lemma smul [NormedSpace ℝ E] {g : α → ℝ} (hg : BRV μ g) (hf : BRV μ f) :
    BRV μ (fun x ↦ g x • f x) :=
  (hg.prod hf).map continuous_smul

lemma norm_sq (hf : BRV μ f) : BRV μ (fun x ↦ ‖f x‖ ^ 2) :=
  hf.map (continuous_norm.pow _)

lemma inner [InnerProductSpace ℝ E] (hf : BRV μ f) {g : α → E} (hg : BRV μ g) :
    BRV μ (fun x ↦ ⟪f x, g x⟫) :=
  (hf.prod hg).map (continuous_fst.inner continuous_snd)

lemma sum {ι : Type*} {w : ι → α → E} (hw : ∀ i, BRV μ (w i)) (s : Finset ι) :
    BRV μ (fun x ↦ ∑ i ∈ s, w i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert i s hi ih => simp_rw [Finset.sum_insert hi]; exact (hw i).add ih

end

lemma mul {f g : α → ℝ} (hf : BRV μ f) (hg : BRV μ g) : BRV μ (fun x ↦ f x * g x) :=
  hf.smul hg

lemma div_const {f : α → ℝ} (hf : BRV μ f) (c : ℝ) : BRV μ (fun x ↦ f x / c) :=
  hf.map (continuous_id'.div_const _)

end BRV

section Hilbert

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def avg (u : ℕ → E) (n : ℕ) : E :=
  (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, u j

lemma norm_avg_le {u : ℕ → E} {C : ℝ} (h : ∀ i, ‖u i‖ ≤ C) {n : ℕ} (hn : 0 < n) :
    ‖avg u n‖ ≤ C := by
  rw [avg, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
    (norm_sum_le (Finset.range n) u).trans (Finset.sum_le_sum fun i _ ↦ h i)

lemma inner_avg (x : E) (u : ℕ → E) (n : ℕ) :
    ⟪x, avg u n⟫ = avg (fun i ↦ ⟪x, u i⟫) n := by
  rw [avg, real_inner_smul_right, inner_sum]; rfl

lemma avg_shift (u : ℕ → ℝ) (c : ℝ) {n : ℕ} (hn : 0 < n) :
    avg u n - c = avg (fun i ↦ u i - c) n := by
  rw [avg, avg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    smul_eq_mul, smul_eq_mul, mul_sub, inv_mul_cancel_left₀ (by positivity)]

lemma cauchy_avg (u : ℕ → E) {C c : ℝ}
    (diag : ∀ i, ⟪u i, u i⟫ ≤ C) (off : ∀ i j, i ≠ j → ⟪u i, u j⟫ = c) :
    CauchySeq (avg u) := by
  let err (n : ℕ) := (n : ℝ)⁻¹ * (C + |c|)
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa only [zero_mul, err, Pi.inv_apply] using
      tendsto_natCast_atTop_atTop.inv_tendsto_atTop.mul_const (C + |c|)
  have est₁ {n} (hn : 0 < n) (i) : |⟪avg u n, u i⟫ - c| ≤ err n := by
    rw [real_inner_comm, inner_avg, avg_shift _ _ hn, avg, smul_eq_mul, abs_mul,
      abs_of_pos (by positivity : 0 < (n : ℝ)⁻¹)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h (j) : ⟪u i, u j⟫ - c = if i = j then ⟪u j, u j⟫ - c else 0 := by
      split
      · subst j; rfl
      · exact sub_eq_zero.mpr (off i j ‹_›)
    simp_rw [h, Finset.sum_ite_eq]
    split
    · exact (abs_sub _ _).trans (add_le_add_left
        ((abs_of_nonneg real_inner_self_nonneg).trans_le (diag i)) _)
    · rw [abs_zero]
      exact add_nonneg (real_inner_self_nonneg.trans (diag i)) (abs_nonneg _)
  have est {n m} (hn : 0 < n) (hm : 0 < m) : |⟪avg u n, avg u m⟫ - c| ≤ err n := by
    rw [inner_avg, avg_shift _ _ hm]
    rw [← Real.norm_eq_abs]
    apply norm_avg_le _ hm
    exact est₁ hn
  refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and
    (herr.eventually (gt_mem_nhds (by positivity : 0 < ε^2 / 4))))
  refine ⟨N, fun n hn m hm ↦ (sq_lt_sq₀ dist_nonneg hε.le).mp ?_⟩
  rw [dist_eq_norm, norm_sub_sq_real, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  obtain ⟨hn,en⟩ := hN n hn
  obtain ⟨hm,em⟩ := hN m hm
  linarith only [(abs_lt.mp ((est hn hn).trans_lt en)).2, (abs_lt.mp ((est hn hm).trans_lt en)).1,
    (abs_lt.mp ((est hm hm).trans_lt em)).2]

end Hilbert

section Random

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Empirical mean. -/
def av (X : ℕ → α → E) (n : ℕ) (x : α) : E := avg (fun i ↦ X i x) n

/-- Hypotheses on a batch. -/
structure Batch (μ : Measure α) (X : ℕ → α → E) (c : ℝ) : Prop where
  rv (i : ℕ) : BRV μ (X i)
  bounded : ∃ C, ∀ᵐ x ∂μ, ∀ i, ‖X i x‖ ≤ C
  off (i j : ℕ) (h : i ≠ j) : ∫ x, ⟪X i x, X j x⟫ ∂μ = c

/-- Testing property of the limit (in fact only eventual equality on tests is needed). -/
def TestLimit (μ : Measure α) (X : ℕ → α → E) (γ : α → E) : Prop :=
  ∀ {Y : α → E}, BRV μ Y → ∀ {d : ℝ}, (∀ᶠ i in atTop, ∫ x, ⟪Y x, X i x⟫ ∂μ = d) →
    ∫ x, ⟪Y x, γ x⟫ ∂μ = d

variable [IsFiniteMeasure μ]

def BRV.lp {X : α → E} (hX : BRV μ X) : Lp E 2 μ := hX.two.toLp X

omit [InnerProductSpace ℝ E] in
lemma BRV.coe_lp {X : α → E} (hX : BRV μ X) : hX.lp =ᵐ[μ] X := hX.two.coeFn_toLp

lemma BRV.inner_lp {X Y : α → E} (hX : BRV μ X) (hY : BRV μ Y) :
    ⟪hX.lp, hY.lp⟫ = ∫ x, ⟪X x, Y x⟫ ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hX.coe_lp, hY.coe_lp] with x hx hy
  rw [hx, hy]

variable {X : ℕ → α → E} {c : ℝ}

lemma avg_lp (h : ∀ i, BRV μ (X i)) (n : ℕ) :
    (avg (fun i ↦ (h i).lp) n : Lp E 2 μ) =ᵐ[μ] av X n := by
  have hs (m : ℕ) : (∑ i ∈ Finset.range m, (h i).lp : Lp E 2 μ) =ᵐ[μ]
      (fun x ↦ ∑ i ∈ Finset.range m, X i x) := by
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact Lp.coeFn_zero ..
    | succ m ih =>
      simp only [Finset.sum_range_succ]
      exact (Lp.coeFn_add _ _).trans (ih.add (h m).coe_lp)
  exact (Lp.coeFn_smul _ _).trans (EventuallyEq.refl _ _ |>.smul (hs n))

variable [ProperSpace E]

lemma Batch.limit (h : Batch μ X c) :
    ∃ γ, BRV μ γ ∧ TendstoInMeasure μ (av X) atTop γ ∧ TestLimit μ X γ := by
  obtain ⟨C,hC⟩ := h.bounded
  let u i := (h.rv i).lp
  have diag (i) : ⟪u i, u i⟫ ≤ ∫ _x, C^2 ∂μ := by
    rw [BRV.inner_lp]
    refine integral_mono_ae ((h.rv i).inner (h.rv i)).int (integrable_const _) ?_
    filter_upwards [hC] with x hx
    exact (real_inner_self_eq_norm_sq _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (hx i) _)
  have off (i j) (hne : i ≠ j) : ⟪u i, u j⟫ = c := by rw [BRV.inner_lp, h.off i j hne]
  obtain ⟨G,hG⟩ := cauchySeq_tendsto_of_complete (cauchy_avg u diag off)
  have ht : TendstoInMeasure μ (av X) atTop G :=
    (tendstoInMeasure_of_tendsto_Lp hG).congr_left (avg_lp h.rv)
  refine ⟨G, BRV.of_bound (Lp.stronglyMeasurable _) ⟨C, ?_⟩, ht, ?_⟩
  · obtain ⟨φ,hφ,ha⟩ := ht.exists_seq_tendsto_ae
    filter_upwards [ha,hC] with x hx hx'
    exact le_of_tendsto hx.norm ((hφ.tendsto_atTop.eventually (eventually_gt_atTop 0)).mono
      fun _ h ↦ norm_avg_le hx' h)
  · intro Y hY d hd
    have hou : Tendsto (fun i ↦ ⟪hY.lp, u i⟫) atTop (𝓝 d) :=
      tendsto_const_nhds.congr' (hd.mono fun i hi ↦ ((hY.inner_lp (h.rv i)).trans hi).symm)
    have hd' : ⟪hY.lp, G⟫ = d := by
      refine tendsto_nhds_unique (tendsto_const_nhds.inner hG) ?_
      simp_rw [inner_avg]
      exact hou.cesaro
    rw [← hd', L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hY.coe_lp] with x hx
    rw [hx]

/-- Identify the Cesàro limit by testing. -/
lemma Batch.tendsto (h : Batch μ X c)
    {Y : α → E} (hY : BRV μ Y)
    (selfY : ∫ x, ⟪Y x, Y x⟫ ∂μ = c)
    (pair : ∀ i, ∫ x, ⟪Y x, X i x⟫ ∂μ = c) :
    TendstoInMeasure μ (av X) atTop Y := by
  obtain ⟨γ, hγ, ht, hl⟩ := h.limit
  have pair' : ∫ x, ⟪Y x, γ x⟫ ∂μ = c := hl hY (.of_forall pair)
  have selfγ : ∫ x, ⟪γ x, γ x⟫ ∂μ = c := by
    refine hl hγ (.of_forall fun i ↦ ?_)
    calc _ = ∫ x, ⟪X i x, γ x⟫ ∂μ := integral_congr_ae (.of_forall fun x ↦ real_inner_comm _ _)
         _ = c := hl (h.rv i) ((eventually_gt_atTop i).mono fun j hj ↦ h.off i j hj.ne)
  have eq : hY.lp = hγ.lp := by
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq_real,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hY.inner_lp, hγ.inner_lp,
      selfY, selfγ, hY.inner_lp, pair']
    ring
  refine ht.congr_right (hγ.coe_lp.symm.trans ?_)
  rw [← eq]
  exact hY.coe_lp

end Random

section Subsequence

variable {β : Type*} [MeasurableSpace β] {ν : Measure β}
variable [PseudoEMetricSpace E] [PseudoEMetricSpace F]

/-- Common subsequence for two limits in measure. No normalization required. -/
lemma joint_subseq {u : ℕ → α → E} {v : ℕ → β → F} {U : α → E} {V : β → F}
    (hu : TendstoInMeasure μ u atTop U) (hv : TendstoInMeasure ν v atTop V) :
    ∃ n : ℕ → ℕ, StrictMono n ∧
      (∀ᵐ x ∂μ, Tendsto (fun i ↦ u (n i) x) atTop (𝓝 (U x))) ∧
      (∀ᵐ y ∂ν, Tendsto (fun i ↦ v (n i) y) atTop (𝓝 (V y))) := by
  obtain ⟨m, h, hm⟩ := hu.exists_seq_tendsto_ae
  obtain ⟨n, h', hn⟩ := (hv.comp h.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨_, h.comp h', hm.mono fun _ hx ↦ hx.comp h'.tendsto_atTop, hn⟩

end Subsequence

end OAI.NumberTheory.BSD.C07.Trial.ProbabilityProof
