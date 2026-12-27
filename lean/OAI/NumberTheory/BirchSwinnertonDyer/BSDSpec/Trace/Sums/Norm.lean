module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Seq
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums

open Set Real MeasureTheory
open scoped ContDiff

variable {μ : Measure ℝ} {f g : ℝ → ℂ} {s : Set ℝ}

lemma l2_nonneg : 0 ≤ l2 f μ := sqrt_nonneg _
lemma l2_sq (f : ℝ → ℂ) (μ : Measure ℝ) :
    l2 f μ ^ 2 = ∫ x, ‖f x‖^2 ∂μ := sq_sqrt (by positivity)

lemma l2_lpNorm (hf : AEStronglyMeasurable f μ) : l2 f μ = lpNorm f 2 μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simp) (by simp) hf]
  simp [l2, sqrt_eq_rpow]

lemma l2_zero : l2 (fun _ => 0) μ = 0 := by simp [l2]

lemma l2_triangle (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    l2 (fun x => f x + g x) μ ≤ l2 f μ + l2 g μ := by
  change l2 (f + g) μ ≤ _
  rw [l2_lpNorm (hf.add hg).aestronglyMeasurable,
    l2_lpNorm hf.aestronglyMeasurable, l2_lpNorm hg.aestronglyMeasurable]
  exact lpNorm_add_le hf (by norm_num)

lemma l2_sum {ι : Type*} {u : Finset ι} {G : ι → ℝ → ℂ}
    (h : ∀ i ∈ u, MemLp (G i) 2 μ) :
    l2 (fun x => ∑ i ∈ u, G i x) μ ≤ ∑ i ∈ u, l2 (G i) μ := by
  rw [l2_lpNorm (memLp_finsetSum u h).aestronglyMeasurable]
  have h' := lpNorm_sum_le h (by norm_num)
  conv => lhs; simp only [← Finset.sum_apply]
  exact h'.trans_eq (Finset.sum_congr rfl fun i hi =>
    (l2_lpNorm (h i hi).aestronglyMeasurable).symm)

lemma l2_cs (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ l2 f μ * l2 g μ := by
  simpa [l2, sqrt_eq_rpow] using
    (integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := f) (g := g)
      HolderConjugate.two_two (by simpa) (by simpa))

lemma l2_cs_int (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ x, f x * g x ∂μ‖ ≤ l2 f μ * l2 g μ :=
  (norm_integral_le_integral_norm _).trans (by simpa using l2_cs hf hg)

lemma l2_const_mul (c : ℂ) : l2 (fun x => c * f x) μ = ‖c‖ * l2 f μ := by
  simp_rw [l2, norm_mul, mul_pow, integral_const_mul, sqrt_mul (sq_nonneg _),
    sqrt_sq (norm_nonneg _)]

lemma l2_integrable (hf : MemLp f 2 μ) : Integrable (fun x => ‖f x‖^2) μ :=
  MemLp.integrable_norm_pow (by simpa) (by decide)

lemma l2_mono (hg : MemLp g 2 μ) (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) : l2 f μ ≤ l2 g μ := by
  refine sqrt_le_sqrt (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (l2_integrable hg) ?_)
  filter_upwards [h] with x hx
  exact pow_le_pow_left₀ (norm_nonneg _) hx _

lemma l2_le_mul {C : ℝ} (hC : 0 ≤ C) (hg : MemLp g 2 μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ C * ‖g x‖) : l2 f μ ≤ C * l2 g μ := by
  have hn : ‖(C:ℂ)‖ = C := by simp [abs_of_nonneg hC]
  rw [← hn, ← l2_const_mul]
  apply l2_mono (hg.const_mul _)
  simpa only [norm_mul, hn] using h

lemma l2_congr (h : ∀ᵐ x ∂μ, ‖f x‖ = ‖g x‖) : l2 f μ = l2 g μ := by
  refine congrArg sqrt (integral_congr_ae ?_)
  filter_upwards [h] with x hx using congrArg (· ^ 2) hx

lemma l2_indicator (hs : MeasurableSet s) :
    l2 (s.indicator f) μ = l2 f (μ.restrict s) := by
  unfold l2
  rw [← integral_indicator hs]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ s <;> simp [hx]

lemma l2_set_le (hf : MemLp f 2 μ) (s : Set ℝ) : l2 f (μ.restrict s) ≤ l2 f μ :=
  sqrt_le_sqrt (setIntegral_le_integral
    (l2_integrable hf) (.of_forall fun _ => sq_nonneg _))

lemma l2_const (c : ℂ) (s : Set ℝ) :
    l2 (fun _ => c) (μ.restrict s) = √(μ.real s) * ‖c‖ := by
  rw [l2, setIntegral_const, smul_eq_mul, sqrt_mul measureReal_nonneg, sqrt_sq (norm_nonneg _)]

lemma l2_bound {C : ℝ} (hC : 0 ≤ C) (hs : μ s ≠ ⊤)
    (h : ∀ᵐ x ∂μ.restrict s, ‖f x‖ ≤ C) :
    l2 f (μ.restrict s) ≤ √(μ.real s) * C := by
  have := isFiniteMeasure_restrict.mpr hs
  have hn : ‖(C:ℂ)‖ = C := by simp [abs_of_nonneg hC]
  rw [← hn, ← l2_const]
  apply l2_mono (memLp_const _)
  simpa only [hn] using h

lemma l2_l1 (hf : MemLp f 2 (μ.restrict s)) (hs : μ s ≠ ⊤) :
    ∫ x in s, ‖f x‖ ∂μ ≤ √(μ.real s) * l2 f (μ.restrict s) := by
  have := isFiniteMeasure_restrict.mpr hs
  simpa [l2_const] using l2_cs (memLp_const (1:ℂ)) hf

lemma l2_set_eq (hs : MeasurableSet s) (hf : Function.support f ⊆ s) :
    l2 f (μ.restrict s) = l2 f μ := by rw [← l2_indicator hs, indicator_eq_self.mpr hf]

lemma continuous_mem2 (hf : Continuous f) (hs : IsCompact s) :
    MemLp f 2 (volume.restrict s) := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hf.continuousOn
  have : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.mpr hs.measure_ne_top
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem hs.measurableSet] with x hx using hC x hx

structure Short (f : ℝ → ℂ) : Prop where
  compact : HasCompactSupport f
  mem : MemLp f 2 volume

lemma Short.integrable (hf : Short f) : Integrable f := by
  have hs : IsCompact (tsupport f) := hf.compact
  have : IsFiniteMeasure (volume.restrict (tsupport f)) :=
    isFiniteMeasure_restrict.mpr hs.measure_ne_top
  have h : IntegrableOn f (tsupport f) := (hf.mem.restrict _).integrable (by norm_num)
  exact h.integrable_of_forall_notMem_eq_zero (fun _ hx => image_eq_zero_of_notMem_tsupport hx)

lemma Short.of_cont (hf : Continuous f) (hc : HasCompactSupport f) :
    Short f := ⟨hc, hf.memLp_of_hasCompactSupport hc⟩

lemma Short.of_cont_indicator (hf : Continuous f) (hs : IsCompact s) :
    Short (s.indicator f) := by
  refine ⟨HasCompactSupport.of_support_subset_isCompact hs ?_,
    (memLp_indicator_iff_restrict hs.measurableSet).mpr (continuous_mem2 hf hs)⟩
  simp

lemma Short.add (hf : Short f) (hg : Short g) : Short (fun x => f x + g x) :=
  ⟨hf.compact.add hg.compact, hf.mem.add hg.mem⟩

lemma Short.mono {C : ℝ} (hg : Short g) (hf : AEStronglyMeasurable f volume)
    (h : ∀ x, ‖f x‖ ≤ C * ‖g x‖) : Short f := by
  refine ⟨HasCompactSupport.of_support_subset_isCompact hg.compact ?_,
    hg.mem.of_le_mul hf (.of_forall h)⟩
  intro x hx
  apply subset_tsupport
  intro h0
  exact hx (by simpa [h0] using h x)

lemma Short.indicator (hf : Short f) (hs : MeasurableSet s) : Short (s.indicator f) := by
  apply hf.mono (C := 1) (hf.mem.aestronglyMeasurable.indicator hs)
  intro x; by_cases hx : x ∈ s <;> simp [hx]

lemma Short.mul (hf : Short f) (hg : Continuous g) : Short (fun x => f x * g x) := by
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn hf.compact hg.continuousOn
  apply hf.mono (C := C) (hf.mem.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  intro x
  rw [Pi.mul_apply, norm_mul, mul_comm]
  by_cases hx : f x = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_right (hC _ (subset_tsupport f hx)) (norm_nonneg _)

lemma Apart.sum_integral_le {ι : Type*} [Fintype ι] {a b : ι → ℝ} (h : Apart a b)
    {w : ℝ → ℝ} (hw : Integrable w μ) (hw' : ∀ x, 0 ≤ w x) :
    ∑ i, ∫ x in Ioc (a i) (b i), w x ∂μ ≤ ∫ x, w x ∂μ := by
  rw [← integral_iUnion_fintype (fun _ => measurableSet_Ioc) h.2
    (fun _ => hw.integrableOn)]
  exact setIntegral_le_integral hw (.of_forall hw')

variable {Y : ℝ} {I : Set ℝ}

lemma Zone.compact (h : Zone Y I) : IsCompact I := by
  rcases h with rfl|rfl|⟨_, rfl⟩ <;> exact isCompact_Icc

lemma Zone.meas (h : Zone Y I) : MeasurableSet I := h.compact.measurableSet

lemma Zone.abs_le (h : Zone Y I) {x : ℝ} (hx : x ∈ I) : |x| ≤ 2*Y := by
  rw [_root_.abs_le]
  rcases h with rfl|rfl|⟨rfl, rfl⟩ <;> obtain ⟨hl, hu⟩ := hx <;> constructor <;> linarith

lemma Zone.volume_le (h : Zone Y I) (hY : 0 ≤ Y) : volume.real I ≤ 2*Y := by
  rcases h with rfl|rfl|⟨rfl, rfl⟩ <;>
    rw [volume_real_Icc] <;> apply max_le <;> linarith

lemma finite_cells {h : ℝ} (hh : 0 < h) (hs : IsCompact s) :
    ∃ k, ∃ a : Fin k → ℝ, Apart a (fun i => a i + h) ∧
      ∀ x ∈ s, ∃ i, x ∈ Ioc (a i) (a i + h) := by
  obtain ⟨u, hu⟩ := hs.bddBelow
  obtain ⟨v, hv⟩ := hs.bddAbove
  let k := ⌊(v-u) / h⌋₊ + 1
  let a := fun i : Fin k => v - ((i.val:ℝ)+1) * h
  refine ⟨k, a, ⟨fun i => by linarith, ?_⟩, ?_⟩
  · have hi {i j : Fin k} (hij : i < j) : a j + h ≤ a i := by
      have h' : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast (Fin.lt_def.mp hij)
      unfold a
      linarith [mul_le_mul_of_nonneg_right h' hh.le]
    intro i j hn
    refine disjoint_left.mpr ?_
    rintro x ⟨h₁,h₂⟩ ⟨h₃,h₄⟩
    rcases lt_or_gt_of_ne hn with hij | hij <;> linarith [hi hij]
  · intro x hx
    have hxv : x ≤ v := hv hx
    let i := ⌊(v-x)/h⌋₊
    have hi : i < k := Nat.lt_succ_of_le (Nat.floor_mono (by gcongr; exact hu hx))
    refine ⟨⟨i,hi⟩, ?_⟩
    have lo : (i:ℝ) * h ≤ v-x :=
      (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (by linarith) hh.le))
    have up : v-x < ((i:ℝ)+1) * h :=
      (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)
    simp only [a, mem_Ioc]
    constructor <;> linarith

variable {h M N : ℝ}

lemma Packs.split (p : Packs f h M) (hf : Short f) (hh : 0 < h) :
    ∃ k, ∃ G : Fin k → ℝ → ℂ,
      (∀ i, Short (G i)) ∧
      (∀ i, ∃ a, Function.support (G i) ⊆ Ioc a (a+h)) ∧
      f = (fun x => ∑ i, G i x) ∧ ∑ i, l2 (G i) ≤ M := by
  obtain ⟨k, a, ha, he⟩ := finite_cells hh hf.compact
  refine ⟨k, fun i => (Ioc (a i) (a i+h)).indicator f,
    fun _ => hf.indicator measurableSet_Ioc, fun i => ⟨a i, by simp⟩, ?_, ?_⟩
  · ext1 x
    by_cases hx : f x = 0
    · simp [indicator, hx]
    obtain ⟨i, hi⟩ := he x (subset_tsupport f hx)
    rw [Finset.sum_eq_single i]
    · exact (indicator_of_mem hi _).symm
    · exact fun j _ hn => indicator_of_notMem
        (fun hj => disjoint_left.mp (ha.2 hn) hj hi) _
    · simp
  · simp only [l2_indicator measurableSet_Ioc]
    exact p _ _ ha

lemma Packs.mono (p : Packs f h M) (hM : M ≤ N) : Packs f h N :=
  fun k a ha => (p k a ha).trans hM

lemma Packs.add (p : Packs f h M) (q : Packs g h N) (hf : Short f) (hg : Short g) :
    Packs (fun x => f x + g x) h (M+N) := by
  intro k a ha
  apply le_trans _ (add_le_add (p k a ha) (q k a ha))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => l2_triangle (hf.mem.restrict _) (hg.mem.restrict _)

lemma Packs.of_mul (p : Packs f h M) (hf : Short f) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ x, ‖g x‖ ≤ C * ‖f x‖) :
    Packs g h (C * M) := by
  intro k a ha
  apply le_trans _ (mul_le_mul_of_nonneg_left (p k a ha) hC)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    l2_le_mul hC (hf.mem.restrict _) (.of_forall hg)

lemma Packs.sum {ι : Type*} [Fintype ι] {G : ι → ℝ → ℂ} {C : ι → ℝ}
    (hG : ∀ i, Short (G i)) (p : ∀ i, Packs (G i) h (C i)) :
    Packs (fun x => ∑ i, G i x) h (∑ i, C i) := by
  intro k a ha
  apply le_trans _ (Finset.sum_le_sum (fun i _ => p i k a ha))
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ => l2_sum (fun i _ => (hG i).mem.restrict _)

lemma Packs.l2_le (p : Packs f h M) (hf : Short f) (hh : 0 < h) : l2 f ≤ M := by
  obtain ⟨k, G, hG, _, he, hm⟩ := p.split hf hh
  rw [he]
  exact (l2_sum fun i _ => (hG i).mem).trans hm

lemma l2_l1_supp (hf : Short f) (hs : MeasurableSet s) (h : Function.support f ⊆ s)
    (hfin : volume s ≠ ⊤) :
    ∫ x, ‖f x‖ ≤ √(volume.real s) * l2 f := by
  have hb := l2_l1 (hf.mem.restrict s) hfin
  rwa [l2_set_eq hs h, setIntegral_eq_integral_of_forall_compl_eq_zero
    (by intro x hx; simp; by_contra h'; exact hx (h h'))] at hb

lemma Packs.l1 (p : Packs f h M) (hf : Short f) (hh : 0 < h) :
    ∫ x, ‖f x‖ ≤ √h * M := by
  obtain ⟨k, G, hG, supp, he, hm⟩ := p.split hf hh
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (sqrt_nonneg _))
  rw [Finset.mul_sum]
  have hi : ∀ i, Integrable (fun x => ‖G i x‖) := fun i => (hG i).integrable.norm
  calc
    _ ≤ ∫ x, ∑ i, ‖G i x‖ := integral_mono hf.integrable.norm
      (integrable_finsetSum _ (fun i _ => hi i)) (by intro x; rw [he]; exact norm_sum_le ..)
    _ ≤ _ := by
      rw [integral_finsetSum _ (fun i _ => hi i)]
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨a, ha⟩ := supp i
      simpa [volume_real_Ioc, hh.le] using
        l2_l1_supp (hG i) measurableSet_Ioc ha (by simp)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums
