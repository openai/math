module

public import Mathlib.Topology.Instances.Real.Lemmas
public import OAI.NumberTheory.RankCircuits.Mean
public import Mathlib.Topology.Compactification.StoneCech
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public noncomputable section

namespace OAI.NumberTheory.RankCircuits.Mean

open Filter Topology

variable {ι α : Type*}

lemma abs_avg_le_of_forall (E : Mean ι) {f : ι → ℝ} {C : ℝ} (h : ∀ i, |f i| ≤ C) :
    |E.avg f| ≤ C := by
  have hb : Bounded f := ⟨C, h⟩
  exact abs_le.mpr ⟨E.ge_const hb fun i => (abs_le.mp (h i)).1,
    E.le_const hb fun i => (abs_le.mp (h i)).2⟩

section

variable {β : ι → Type*}

lemma Bounded.sigmaAvg {f : (Σ i, β i) → ℝ} (hf : Bounded f) (D : ∀ i, Mean (β i)) :
    Bounded (fun i => (D i).avg fun x => f ⟨i, x⟩) := by
  obtain ⟨C, h⟩ := hf
  exact ⟨C, fun i => (D i).abs_avg_le_of_forall fun _ => h _⟩

/-- Composite mean on pairs. -/
def bindSigma (E : Mean ι) (D : ∀ i, Mean (β i)) : Mean (Σ i, β i) where
  avg f := E.avg fun i => (D i).avg fun x => f ⟨i, x⟩
  const _ := by simp
  add _ _ := by simp
  const_mul _ _ := by simp
  mono hf hg h := E.mono (hf.sigmaAvg D) (hg.sigmaAvg D) fun i =>
    (D i).mono (hf.comp _) (hg.comp _) fun _ => h _

lemma bindSigma_avg (E : Mean ι) (D : ∀ i, Mean (β i)) (f : (Σ i, β i) → ℝ) :
    (E.bindSigma D).avg f = E.avg fun i => (D i).avg fun x => f ⟨i, x⟩ := rfl

end

/-- Prescribe the mean on a family of functions given a compatible value prescription.
It suffices to close the family under addition and negation and check pointwise upper bounds. -/
theorem exists_avg (P : (ι → ℝ) → ℝ → Prop)
    (h0 : P (fun _ => 0) 0)
    (ha : ∀ ⦃f g a b⦄, P f a → P g b → P (fun i => f i + g i) (a + b))
    (hn : ∀ ⦃f a⦄, P f a → P (fun i => -f i) (-a))
    (hu : ∀ ⦃f a c⦄, P f a → (∀ i, f i ≤ c) → a ≤ c) :
    ∃ E : Mean ι, ∀ ⦃f a⦄, P f a → Bounded f → E.avg f = a := by
  obtain ⟨E, h⟩ := exists_by_tests
    (fun g => ∃ f a, P f a ∧ g = fun i => f i - a)
    ⟨_, _, h0, funext fun _ => (sub_zero 0).symm⟩
    (by
      rintro _ _ ⟨_, _, hf, rfl⟩ ⟨_, _, hg, rfl⟩
      exact ⟨_, _, ha hf hg, funext fun _ => sub_add_sub_comm ..⟩)
    (by
      rintro _ ⟨f, a, h, rfl⟩ b hb
      simpa using hu h fun i => sub_le_iff_le_add.mp (hb i))
  refine ⟨E, ?_⟩
  have h' {f a} (p : P f a) (b : Bounded f) : a ≤ E.avg f := by
    simpa using h _ ⟨f, a, p, rfl⟩ (b.sub (.const _))
  exact fun _ _ p b => le_antisymm (by simpa using h' (hn p) b.neg) (h' p b)

private lemma stoneLimit {f : ι → ℝ} (hf : Bounded f) :
    ∃ g : Ultrafilter ι → ℝ, Continuous g ∧ ∀ u : Ultrafilter ι, Tendsto f u (𝓝 (g u)) := by
  obtain ⟨C, h⟩ := hf
  let x (i) : Set.Icc (-C) C := ⟨f i, abs_le.mp (h i)⟩
  refine ⟨_, (continuous_ultrafilter_extend x).subtype_val, fun u => ?_⟩
  exact continuous_subtype_val.continuousAt.tendsto.comp
    (show Tendsto x ↑u (𝓝 (Ultrafilter.extend x u)) from ultrafilter_extend_eq_iff.mp rfl)

lemma Bounded.tendsto_limUnder {f : ι → ℝ} (hf : Bounded f) (u : Ultrafilter ι) :
    Tendsto f u (𝓝 (limUnder u f)) := by
  obtain ⟨g, _, h⟩ := stoneLimit hf
  rw [(h u).limUnder_eq]
  exact h u

lemma Bounded.continuous_limUnder {f : ι → ℝ} (hf : Bounded f) :
    Continuous (fun u : Ultrafilter ι => limUnder u f) := by
  obtain ⟨g, cg, h⟩ := stoneLimit hf
  exact cg.congr fun u => (h u).limUnder_eq.symm

private theorem ofUltra_aux (u : Ultrafilter ι) :
    ∃ E : Mean ι, ∀ ⦃f a⦄, Tendsto f u (𝓝 a) → Bounded f → E.avg f = a :=
  exists_avg _ tendsto_const_nhds (fun _ _ _ _ h k => h.add k)
    (fun _ _ h => h.neg) (fun _ _ _ h k => le_of_tendsto h (.of_forall k))

/-- A mean computing ultrafilter limits. -/
@[no_expose] def ofUltra (u : Ultrafilter ι) : Mean ι := (ofUltra_aux u).choose

lemma ofUltra_avg (u : Ultrafilter ι) {f : ι → ℝ} (hf : Bounded f) :
    (ofUltra u).avg f = limUnder u f :=
  (ofUltra_aux u).choose_spec (hf.tendsto_limUnder u) hf

lemma tendsto_ofUltra_avg (u : Ultrafilter ι) {f : ι → ℝ} (hf : Bounded f) :
    Tendsto f u (𝓝 ((ofUltra u).avg f)) :=
  ofUltra_avg u hf ▸ hf.tendsto_limUnder u

section

variable (E : Mean ι)

lemma Bounded.indicator {f : ι → ℝ} (hf : Bounded f) (s : Set ι) :
    Bounded (s.indicator f) := by
  classical
  obtain ⟨C, h⟩ := hf
  refine ⟨C, fun i => le_trans ?_ (h i)⟩
  by_cases i ∈ s <;> simp [*]

/-- Mean of a set. -/
def mass (s : Set ι) : ℝ := E.avg (s.indicator fun _ => 1)

@[simp] lemma mass_univ : E.mass Set.univ = 1 := by simp [mass]
@[simp] lemma mass_empty : E.mass ∅ = 0 := by simp [mass]

lemma mass_mono : Monotone E.mass := by
  intro s t h
  refine E.mono ((Bounded.const 1).indicator s) ((Bounded.const 1).indicator t) ?_
  exact Set.indicator_le_indicator_of_subset h (fun _ => zero_le_one)

lemma mass_nonneg (s : Set ι) : 0 ≤ E.mass s :=
  E.mass_empty ▸ E.mass_mono (Set.empty_subset s)

lemma mass_le_one (s : Set ι) : E.mass s ≤ 1 :=
  E.mass_univ ▸ E.mass_mono (Set.subset_univ s)

lemma mass_union_le (s t : Set ι) : E.mass (s ∪ t) ≤ E.mass s + E.mass t := by
  classical
  have b (u : Set ι) := (Bounded.const 1).indicator u
  unfold mass
  rw [← E.add]
  apply E.mono (b _) ((b s).add (b t))
  intro i
  by_cases i ∈ s <;> by_cases i ∈ t <;> simp [*]

lemma mass_compl (s : Set ι) : E.mass sᶜ = 1 - E.mass s := by
  classical
  unfold mass
  rw [eq_sub_iff_add_eq, ← E.add]
  refine Eq.trans ?_ (E.const 1)
  congr 1
  ext i
  by_cases i ∈ s <;> simp [*]

lemma mass_map (g : ι → α) (s : Set α) : (E.map g).mass s = E.mass (g ⁻¹' s) := by
  classical
  rfl

lemma mass_ofUltra (u : Ultrafilter ι) (s : Set ι) [Decidable (s ∈ u)] :
    (ofUltra u).mass s = if s ∈ u then 1 else 0 := by
  refine (ofUltra_aux u).choose_spec ?_ ((Bounded.const 1).indicator s)
  split
  · exact tendsto_const_nhds.congr'
      (eventually_of_mem ‹s ∈ u› fun _ h => (Set.indicator_of_mem h _).symm)
  · exact tendsto_const_nhds.congr'
      (eventually_of_mem (Ultrafilter.compl_mem_iff_notMem.mpr ‹¬_›)
        fun _ h => (Set.indicator_of_notMem h _).symm)

/-- Full-mean events. -/
def fullFilter : Filter ι where
  sets := {s | E.mass sᶜ ≤ 0}
  univ_sets := by simp
  sets_of_superset h k := (E.mass_mono (Set.compl_subset_compl.mpr k)).trans h
  inter_sets := by
    rintro s t hs ht
    change E.mass (s ∩ t)ᶜ ≤ 0
    rw [Set.compl_inter]
    exact (E.mass_union_le ..).trans (add_nonpos hs ht)

lemma frequently_iff_mass_pos (s : Set ι) :
    (∃ᶠ i in E.fullFilter, i ∈ s) ↔ 0 < E.mass s := by
  change (¬E.mass sᶜᶜ ≤ 0) ↔ _
  rw [compl_compl, not_le]

lemma mono_of_eventually {f g} (hf : Bounded f) (hg : Bounded g)
    (h : ∀ᶠ i in E.fullFilter, f i ≤ g i) : E.avg f ≤ E.avg g := by
  classical
  let s := {i | f i ≤ g i}ᶜ
  have hs : E.mass s = 0 := le_antisymm h (E.mass_nonneg _)
  obtain ⟨C, hC⟩ := hf.sub hg
  calc
    E.avg f ≤ E.avg (fun i => g i + C * s.indicator (fun _ => 1) i) := by
      refine E.mono hf (hg.add (((Bounded.const 1).indicator s).const_mul C)) ?_
      intro i
      by_cases hi : i ∈ s
      · rw [Set.indicator_of_mem hi, mul_one]
        exact sub_le_iff_le_add'.mp (abs_le.mp (hC i)).2
      · rw [Set.indicator_of_notMem hi, mul_zero, add_zero]
        simpa [s] using hi
    _ = E.avg g := by rw [add, const_mul, ← mass, hs, mul_zero, add_zero]

/-- Closed support inside the Stone space of all ultrafilters. -/
def support : Set (Ultrafilter ι) := {u | ∀ s ∈ u, 0 < E.mass s}

lemma mem_support_iff (u : Ultrafilter ι) : u ∈ E.support ↔ ↑u ≤ E.fullFilter := by
  constructor
  · intro h s hs
    by_contra k
    exact (h _ (Ultrafilter.compl_mem_iff_notMem.mpr k)).not_ge hs
  · intro h s hs
    rw [← E.frequently_iff_mass_pos]
    exact ((show ∀ᶠ i in ↑u, i ∈ s from hs).frequently).filter_mono h

lemma isClosed_support : IsClosed E.support := by
  have h : E.support = ⋂ s ∈ E.fullFilter, {u : Ultrafilter ι | s ∈ u} := by
    ext u
    simp only [mem_support_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  rw [h]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => ultrafilter_isClosed_basic _

instance : CompactSpace E.support := isCompact_iff_compactSpace.mp E.isClosed_support.isCompact

lemma avg_le_of_support {f : ι → ℝ} (hf : Bounded f) {c : ℝ}
    (h : ∀ u ∈ E.support, limUnder u f ≤ c) : E.avg f ≤ c := by
  refine le_of_forall_gt_imp_ge_of_dense fun c' hc' => ?_
  rw [← E.const c']
  refine E.mono_of_eventually hf (.const _) ?_
  refine mem_iff_ultrafilter.mpr fun u hu => ?_
  exact (hf.tendsto_limUnder u).eventually
    (ge_mem_nhds ((h u ((E.mem_support_iff _).mpr hu)).trans_lt hc'))

lemma bounded_of_continuous [TopologicalSpace ι] [CompactSpace ι]
    {f : ι → ℝ} (hf : Continuous f) : Bounded f := by
  obtain ⟨C, h⟩ := (isCompact_range hf.abs).bddAbove
  exact ⟨C, fun i => h ⟨i, rfl⟩⟩

private lemma exists_supportMean₀ :
    ∃ D : Mean E.support, ∀ f : ι → ℝ, Bounded f →
      D.avg (fun u => limUnder u.val f) = E.avg f := by
  obtain ⟨D, hD⟩ := exists_avg
    (fun (g : E.support → ℝ) a =>
      ∃ f, Bounded f ∧ (∀ u, Tendsto f u.val (𝓝 (g u))) ∧ E.avg f = a)
    ⟨_, .const 0, fun _ => tendsto_const_nhds, E.const 0⟩
    (by
      rintro _ _ _ _ ⟨_, hf, cf, rfl⟩ ⟨_, hg, cg, rfl⟩
      exact ⟨_, hf.add hg, fun u => (cf u).add (cg u), E.add ..⟩)
    (by
      rintro _ _ ⟨_, hf, cf, rfl⟩
      exact ⟨_, hf.neg, fun u => (cf u).neg, E.neg _⟩)
    (by
      rintro _ _ _ ⟨_, hf, cf, rfl⟩ h
      exact E.avg_le_of_support hf fun u hu =>
        (cf ⟨u, hu⟩).limUnder_eq.trans_le (h _))
  exact ⟨D, fun f hf => hD ⟨f, hf, fun u => hf.tendsto_limUnder _, rfl⟩
    (bounded_of_continuous (hf.continuous_limUnder.comp continuous_subtype_val))⟩

end

section

open MeasureTheory

variable [TopologicalSpace ι]

/-- Bounded convergence up to pointwise limits of continuous functions. -/
def DCT (E : Mean ι) : Prop :=
  ∀ (g : ℕ → ι → ℝ) (h : ι → ℝ) (c : ℝ), (∀ n, Continuous (g n)) →
    (∀ᶠ n in atTop, ∀ i, |g n i| ≤ c) →
    (∀ i, Tendsto (fun n => g n i) atTop (𝓝 (h i))) →
    Tendsto (fun n => E.avg (g n)) atTop (𝓝 (E.avg h))

/-- Upgrade a mean on a compact Hausdorff space to one supporting bounded convergence. -/
theorem exists_dct [T2Space ι] [CompactSpace ι] (E : Mean ι) :
    ∃ D : Mean ι, (∀ f, Continuous f → D.avg f = E.avg f) ∧ D.DCT := by
  borelize ι
  let L : CompactlySupportedContinuousMap ι ℝ →ₚ[ℝ] ℝ :=
    { toFun := fun f => E.avg f
      map_add' := fun f g => E.add f g
      map_smul' := fun c f => E.const_mul c f
      monotone' := fun {f g} =>
        E.mono (bounded_of_continuous f.continuous) (bounded_of_continuous g.continuous) }
  let μ := RealRMK.rieszMeasure L
  have eqμ {f : ι → ℝ} (hf : Continuous f) : (∫ i, f i ∂μ) = E.avg f :=
    RealRMK.integral_rieszMeasure L ⟨⟨f, hf⟩, .of_compactSpace _⟩
  obtain ⟨D, hD⟩ := exists_avg (fun f a => Integrable f μ ∧ (∫ i, f i ∂μ) = a)
    ⟨integrable_const _, integral_zero ..⟩
    (by
      rintro f g _ _ ⟨hf, rfl⟩ ⟨hg, rfl⟩
      exact ⟨hf.add hg, integral_add hf hg⟩)
    (by rintro f _ ⟨hf, rfl⟩; exact ⟨hf.neg, integral_neg _⟩)
    (by
      rintro f _ c ⟨hf, rfl⟩ h
      exact (integral_mono hf (integrable_const _) h).trans_eq
        ((eqμ continuous_const).trans (E.const c)))
  have eqD {f : ι → ℝ} (hf : Continuous f) : D.avg f = ∫ i, f i ∂μ :=
    hD ⟨hf.integrable_of_hasCompactSupport (.of_compactSpace _), rfl⟩ (bounded_of_continuous hf)
  refine ⟨D, fun _ hf => (eqD hf).trans (eqμ hf), ?_⟩
  intro g h c hg hb hl
  have hm (n) : AEStronglyMeasurable (g n) μ := (hg n).aestronglyMeasurable
  have bh (i) : |h i| ≤ c :=
    le_of_tendsto ((hl i).abs) (hb.mono fun _ hn => hn i)
  have ih : Integrable h μ :=
    (integrable_const c).mono'
      (aestronglyMeasurable_of_tendsto_ae atTop hm (.of_forall hl))
      (.of_forall fun i => by rw [Real.norm_eq_abs]; exact bh i)
  rw [hD ⟨ih, rfl⟩ ⟨c, bh⟩]
  refine (tendsto_integral_filter_of_dominated_convergence (fun _ => c)
    (.of_forall hm) ?_ (integrable_const _) (.of_forall hl)).congr fun n => (eqD (hg n)).symm
  exact hb.mono fun n hn => .of_forall fun i => by rw [Real.norm_eq_abs]; exact hn i

end

section

variable (E : Mean ι)

private lemma exists_supportMean :
    ∃ D : Mean E.support, (∀ f : ι → ℝ, Bounded f →
      D.avg (fun u => limUnder u.val f) = E.avg f) ∧ D.DCT := by
  obtain ⟨D, hD⟩ := E.exists_supportMean₀
  obtain ⟨D', h, d⟩ := D.exists_dct
  exact ⟨D', fun f hf =>
    (h _ (hf.continuous_limUnder.comp continuous_subtype_val)).trans (hD f hf), d⟩

/-- A mean on the support with bounded convergence. -/
@[no_expose] def supportMean : Mean E.support := E.exists_supportMean.choose

lemma supportMean_avg {f : ι → ℝ} (hf : Bounded f) :
    E.supportMean.avg (fun u => limUnder u.val f) = E.avg f :=
  E.exists_supportMean.choose_spec.1 f hf

lemma supportMean_dct : E.supportMean.DCT := E.exists_supportMean.choose_spec.2

end

end OAI.NumberTheory.RankCircuits.Mean
