module
public import OAI.NumberTheory.BSD.RADCOM.ST.Rotation
/-!
# Integration on prime windows

Measurability, integrability, sum formulas, basic germ limits.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Function Filter Topology Set
open scoped ENNReal

namespace OAI.NumberTheory.BSD.RADCOM

namespace EvalBase
variable (B : EvalBase)

lemma measurableSet_iff {s : Set B.Site} :
    MeasurableSet s ↔ ∀ p, MeasurableSet (Sigma.mk p ⁻¹' s) := MeasurableSpace.measurableSet_iInf

lemma measurableEmbedding_mk (p) : MeasurableEmbedding (Sigma.mk p : B.Ω p → B.Site) := by
  have inj : Injective (Sigma.mk p : B.Ω p → B.Site) :=
    fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
  refine ⟨inj, fun _ hs ↦ B.measurableSet_iff.mp hs p, fun s hs ↦ ?_⟩
  rw [B.measurableSet_iff]
  intro q
  by_cases hpq : p = q
  · subst q; rwa [preimage_image_eq s inj]
  · have : Sigma.mk q ⁻¹' (Sigma.mk p '' s) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, h⟩ ↦ hpq (Sigma.mk.inj h).1
    rw [this]
    exact .empty


lemma measurable_iff {X : Type*} [MeasurableSpace X] {f : B.Site → X} :
    Measurable f ↔ ∀ p, Measurable fun ω ↦ f ⟨p, ω⟩ :=
  ⟨fun h p ↦ h.comp (B.measurableEmbedding_mk p).measurable,
    fun h _ hs ↦ B.measurableSet_iff.mpr fun p ↦ h p hs⟩

lemma β_apply (s : Set B.Site) :
    B.β s = ∑' p, ENNReal.ofReal (pWeight p.val) * B.μ p (Sigma.mk p ⁻¹' s) := by
  simp_rw [β, Measure.sum_apply_of_countable, Measure.smul_apply,
    (B.measurableEmbedding_mk _).map_apply, smul_eq_mul]

lemma hasSum_integral {f : B.Site → ℝ} (hf : Integrable f B.β) :
    HasSum (fun p ↦ pWeight p.val * ∫ ω, f ⟨p, ω⟩ ∂(B.μ p)) (∫ x, f x ∂B.β) := by
  unfold β at hf ⊢
  simpa only [integral_smul_measure, (B.measurableEmbedding_mk _).integral_map, smul_eq_mul,
    ENNReal.toReal_ofReal (pWeight_pos _).le] using hasSum_integral_measure hf

lemma integrable {f : B.Site → ℝ}
    (hf : ∀ p, Integrable (fun ω ↦ f ⟨p, ω⟩) (B.μ p))
    (hs : Summable fun p ↦ pWeight p.val * ∫ ω, ‖f ⟨p, ω⟩‖ ∂(B.μ p)) :
    Integrable f B.β := by
  unfold β
  refine integrable_sum_measure ?_ ?_
  · exact fun p ↦ ((B.measurableEmbedding_mk p).integrable_map_iff.mpr
      (hf p)).smul_measure ENNReal.ofReal_ne_top
  · simpa only [integral_smul_measure, (B.measurableEmbedding_mk _).integral_map, smul_eq_mul,
      ENNReal.toReal_ofReal (pWeight_pos _).le]

/-- Finite set of good primes in a log window. -/
def bandPrimes (n a b : ℝ) : Finset B.good :=
  have h : {p : B.good | logPrime p - n ∈ Icc a b}.Finite :=
    ((finite_logPrime_le (b+n)).preimage Subtype.val_injective.injOn).subset
      (fun _ hp ↦ sub_le_iff_le_add.mp hp.2)
  h.toFinset

@[simp] lemma mem_bandPrimes {n a b : ℝ} {p} :
    p ∈ B.bandPrimes n a b ↔ logPrime p - n ∈ Icc a b := Set.Finite.mem_toFinset _

/-- Sites in a log window. -/
def band (n a b : ℝ) : Set B.Site :=
  {x | logPrime x.1 - n ∈ Icc a b}

lemma mem_band {n a b : ℝ} {x} :
    x ∈ B.band n a b ↔ logPrime x.1 - n ∈ Icc a b := Iff.rfl

lemma measurableSet_band (n a b : ℝ) : MeasurableSet (B.band n a b) :=
  show MeasurableSet ((fun x : B.Site ↦ logPrime x.1 - n) ⁻¹' Icc a b) from
    (B.measurable_iff.mpr fun p ↦ measurable_const (a := logPrime p - n)) measurableSet_Icc

lemma β_band (n a b : ℝ) :
    B.β (B.band n a b) = ∑ p ∈ B.bandPrimes n a b, ENNReal.ofReal (pWeight p) := by
  rw [B.β_apply, tsum_eq_sum (s := B.bandPrimes n a b)]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [mem_bandPrimes] at hp
    simp [band, hp, -mem_Icc]
  · intro p hp
    rw [mem_bandPrimes] at hp
    simp [band, hp, -mem_Icc]

lemma β_band_lt_top (n a b : ℝ) : B.β (B.band n a b) < ∞ := by
  rw [B.β_band]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

instance (n a b : ℝ) : IsFiniteMeasure (B.β.restrict (B.band n a b)) :=
  by constructor; rw [Measure.restrict_apply_univ]; apply β_band_lt_top

lemma integral_band {n a b : ℝ} {f : B.Site → ℝ} (hf : IntegrableOn f (B.band n a b) B.β) :
    ∫ x in B.band n a b, f x ∂B.β =
      ∑ p ∈ B.bandPrimes n a b, pWeight p * ∫ ω, f ⟨p, ω⟩ ∂(B.μ p) := by
  have hm := B.measurableSet_band n a b
  rw [← integral_indicator hm, ← (B.hasSum_integral ((integrable_indicator_iff hm).mpr hf)).tsum_eq,
    tsum_eq_sum (s := B.bandPrimes n a b)]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [mem_bandPrimes] at hp
    simp [indicator, mem_band, hp]
  · intro p hp
    rw [mem_bandPrimes] at hp
    simp [indicator, mem_band, hp]

lemma integrableOn_band {n a b : ℝ} {f : B.Site → ℝ}
    (hf : ∀ p ∈ B.bandPrimes n a b, Integrable (fun ω ↦ f ⟨p, ω⟩) (B.μ p)) :
    IntegrableOn f (B.band n a b) B.β := by
  rw [← integrable_indicator_iff (B.measurableSet_band n a b)]
  refine B.integrable ?_ ?_
  · intro p
    by_cases hp : logPrime p - n ∈ Icc a b
    · simpa [indicator, mem_band, hp] using hf p ((mem_bandPrimes _).mpr hp)
    · simp [indicator, mem_band, hp]
  · refine summable_of_ne_finset_zero (s := B.bandPrimes n a b) fun p hp ↦ ?_
    rw [mem_bandPrimes] at hp
    simp [indicator, mem_band, hp]

end EvalBase

namespace Rotation
variable {B : EvalBase} {G : QGroup} (R : Rotation B G)

@[simp] lemma α_t (x) : (R.α x).t = logPrime x.1 := rfl
@[simp] lemma α_g (x) : (R.α x).g = R.h x.1 x.2 := rfl
@[simp] lemma θ_t (n x) : (R.θ n x).t = logPrime x.1 - n := rfl
@[simp] lemma θ_g (n x) : (R.θ n x).g = R.h x.1 x.2 := rfl

lemma θ_eq (n x) : R.θ n x = R.α x / Z.tau n := by ext <;> simp

lemma mul_θ (m n x) : Z.tau m * R.θ n x = R.θ (n-m) x := by
  apply Z.ext
  · simp only [Z.t_mul, Z.tau_t, θ_t]
    abel
  · simp

@[fun_prop] lemma measurable_α : Measurable R.α :=
  B.measurable_iff.mpr fun p ↦ Z.measurable_mk (measurable_const (a := logPrime p)) (R.measurable p)

@[fun_prop] lemma measurable_θ (n) : Measurable (R.θ n) := by
  rw [funext (R.θ_eq n)]
  exact R.measurable_α.div_const _

lemma preserve_window (n) : MeasurePreserving (R.θ n) B.β (R.window n) :=
  ⟨R.measurable_θ n, rfl⟩

lemma preserve_band (n a b) :
    MeasurePreserving (R.θ n) (B.β.restrict (B.band n a b))
      ((R.window n).restrict (Z.t ⁻¹' Icc a b)) :=
  (R.preserve_window n).restrict_preimage (Z.measurable_t measurableSet_Icc)

lemma preserve_mul_window (m n) :
    MeasurePreserving (Z.tau m * ·) (R.window n) (R.window (n-m)) := by
  have hm : Measurable (fun z : Z G ↦ Z.tau m * z) := by fun_prop
  refine ⟨hm, ?_⟩
  rw [window, Measure.map_map hm (R.measurable_θ n), Function.comp_def, funext (R.mul_θ m n)]
  rfl

instance (n) : IsFiniteMeasureOnCompacts (R.window n) where
  lt_top_of_isCompact K hK := by
    obtain ⟨a, ha⟩ := hK.bddBelow_image Z.continuous_t.continuousOn
    obtain ⟨b, hb⟩ := hK.bddAbove_image Z.continuous_t.continuousOn
    rw [← (R.preserve_window n).measure_preimage hK.measurableSet.nullMeasurableSet]
    refine lt_of_le_of_lt (measure_mono ?_) (B.β_band_lt_top n a b)
    intro x hx
    have ht : logPrime x.1 - n ∈ Z.t '' K := ⟨R.θ n x, hx, rfl⟩
    exact ⟨ha ht, hb ht⟩

lemma integral_window {n} {f : Z G → ℝ} (hf : Integrable f (R.window n)) :
    ∫ z, f z ∂(R.window n) = ∑' p, pWeight p.val * ∫ ω, f (R.θ n ⟨p, ω⟩) ∂(B.μ p) :=
  (integral_map (R.measurable_θ n).aemeasurable hf.aestronglyMeasurable).trans
    (B.hasSum_integral ((R.preserve_window n).integrable_comp_of_integrable hf)).tsum_eq.symm

namespace Germ
variable {R} (g : R.Germ)

/-- Projection to time index. -/
def U : Ultrafilter ℝ := g.u.map Prod.fst

lemma tendsto_U : Tendsto Prod.fst g.u.toFilter g.U.toFilter := le_rfl
lemma U_le : g.U.toFilter ≤ atTop := g.time

lemma tendsto_t :
    Tendsto (fun i ↦ logPrime i.2.1 - i.1) g.u.toFilter (𝓝 g.z.t) :=
  (Z.continuous_t.tendsto _).comp g.tendsto

lemma tendsto_log : Tendsto (fun i ↦ logPrime i.2.1) g.u.toFilter atTop := by
  simpa only [sub_add_cancel] using g.tendsto_t.add_atTop g.time

lemma tendsto_prime : Tendsto (fun i ↦ i.2.1) g.u.toFilter cofinite := by
  refine le_cofinite_iff_eventually_ne.mpr fun p ↦ ?_
  rw [eventually_map]
  filter_upwards [g.tendsto_log.eventually (eventually_gt_atTop (logPrime p))]
  intro i hi heq
  rw [heq] at hi
  exact lt_irrefl _ hi

lemma eventually_band {a b : ℝ} (h : g.z.t ∈ Ioo a b) :
    ∀ᶠ i in g.u.toFilter, i.2 ∈ B.band i.1 a b :=
  g.tendsto_t (Icc_mem_nhds h.1 h.2)

end Germ

end Rotation
end OAI.NumberTheory.BSD.RADCOM
