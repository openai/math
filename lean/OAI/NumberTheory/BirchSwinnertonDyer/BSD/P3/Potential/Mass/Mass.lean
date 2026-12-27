module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Defs

/-! # Operations on masses -/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

namespace BSD.P3.Potential
namespace Mass

variable {μ ν : Mass} {s t : Set ℂ}

@[simp] lemma pos_ofMeasure (σ : Measure ℂ) : (ofMeasure σ).pos = σ := rfl

@[simp] lemma neg_ofMeasure (σ : Measure ℂ) : (ofMeasure σ).neg = 0 := rfl

@[simp] lemma pos_zero : (0 : Mass).pos = 0 := rfl

@[simp] lemma neg_zero : (0 : Mass).neg = 0 := rfl

@[simp] lemma pos_add (μ ν : Mass) : (μ + ν).pos = μ.pos + ν.pos := rfl

@[simp] lemma neg_add (μ ν : Mass) : (μ + ν).neg = μ.neg + ν.neg := rfl

@[simp] lemma pos_neg (μ : Mass) : (-μ).pos = μ.neg := rfl

@[simp] lemma neg_neg (μ : Mass) : (-μ).neg = μ.pos := rfl

@[simp] lemma pos_sub (μ ν : Mass) : (μ - ν).pos = μ.pos + ν.neg := rfl

@[simp] lemma neg_sub (μ ν : Mass) : (μ - ν).neg = μ.neg + ν.pos := rfl

@[simp] lemma pos_restrict (μ : Mass) (s) : (μ.restrict s).pos = μ.pos.restrict s := rfl

@[simp] lemma neg_restrict (μ : Mass) (s) : (μ.restrict s).neg = μ.neg.restrict s := rfl

/-- On a component for which the map is a.e. measurable, this is ordinary pushforward. -/
lemma mapMeasure_eq {σ : Measure ℂ} {f : ℂ → ℂ} (h : AEMeasurable f σ) :
    mapMeasure σ f = σ.map f := by
  rw [mapMeasure, dite_eq_left h, Measure.mapₗ_mk_apply_of_aemeasurable h]

@[simp] lemma pos_map (μ : Mass) (f) : (μ.map f).pos = mapMeasure μ.pos f := rfl

@[simp] lemma neg_map (μ : Mass) (f) : (μ.map f).neg = mapMeasure μ.neg f := rfl

lemma sub_def (μ ν : Mass) : μ - ν = μ + -ν := rfl

lemma smul_def (r : ℝ) (μ : Mass) :
    r • μ = if 0 ≤ r then
      ⟨ENNReal.ofReal r • μ.pos, ENNReal.ofReal r • μ.neg⟩ else
      ⟨ENNReal.ofReal (-r) • μ.neg, ENNReal.ofReal (-r) • μ.pos⟩ := rfl

/-- Sum of the two measures; serves as an upper bound on total variation. -/
def total (μ : Mass) : Measure ℂ := μ.pos + μ.neg

lemma total_lt_top : μ.total s < ⊤ ↔ μ.pos s < ⊤ ∧ μ.neg s < ⊤ := by
  rw [total, Measure.add_apply, ENNReal.add_lt_top]

@[simp] lemma total_zero : (0 : Mass).total = 0 := by simp [total]

@[simp] lemma total_ofMeasure (σ : Measure ℂ) : (ofMeasure σ).total = σ := by simp [total]

@[simp] lemma total_neg (μ : Mass) : (-μ).total = μ.total := by simp [total, add_comm]

@[simp] lemma total_add (μ ν : Mass) : (μ + ν).total = μ.total + ν.total := by
  simp [total, add_add_add_comm μ.pos ν.pos]

@[simp] lemma total_sub (μ ν : Mass) : (μ - ν).total = μ.total + ν.total := by simp [sub_def]

@[simp] lemma total_smul (r : ℝ) (μ : Mass) :
    (r • μ).total = ENNReal.ofReal |r| • μ.total := by
  rw [smul_def, total, total]
  split
  · rw [abs_of_nonneg ‹_›, smul_add]
  · rw [abs_of_neg (not_le.mp ‹_›), smul_add, add_comm]

lemma finiteOn_iff : μ.FiniteOn s ↔ ∀ ⦃K⦄, IsCompact K → K ⊆ s → μ.total K < ⊤ := by
  constructor
  · intro h K hK hs
    exact total_lt_top.mpr ⟨h.pos hK hs, h.neg hK hs⟩
  · intro h
    exact ⟨fun _ hK hs => (total_lt_top.mp (h hK hs)).1,
      fun _ hK hs => (total_lt_top.mp (h hK hs)).2⟩

namespace FiniteOn

lemma total (h : μ.FiniteOn s) {K} (hK : IsCompact K) (hKs : K ⊆ s) :
    μ.total K < ⊤ := finiteOn_iff.mp h hK hKs

lemma mono (h : μ.FiniteOn s) (hts : t ⊆ s) : μ.FiniteOn t :=
  finiteOn_iff.mpr fun _ hK hKt => h.total hK (hKt.trans hts)

lemma ofMeasure {σ : Measure ℂ} (h : ∀ ⦃K⦄, IsCompact K → K ⊆ s → σ K < ⊤) :
    (ofMeasure σ).FiniteOn s := by rwa [finiteOn_iff, total_ofMeasure]

lemma zero : FiniteOn 0 s := by simp [finiteOn_iff]

lemma add (h : μ.FiniteOn s) (h' : ν.FiniteOn s) : (μ + ν).FiniteOn s := by
  rw [finiteOn_iff, total_add]
  intro K hK hKs
  rw [Measure.add_apply]
  exact ENNReal.add_lt_top.mpr ⟨h.total hK hKs, h'.total hK hKs⟩

lemma neg' (h : μ.FiniteOn s) : (-μ).FiniteOn s := by
  rwa [finiteOn_iff, total_neg, ← finiteOn_iff]

lemma sub (h : μ.FiniteOn s) (h' : ν.FiniteOn s) : (μ - ν).FiniteOn s :=
  h.add h'.neg'

lemma smul (h : μ.FiniteOn s) (r : ℝ) : (r • μ).FiniteOn s := by
  rw [finiteOn_iff, total_smul]
  exact fun _ hK hKs => ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h.total hK hKs)

lemma sum {ι : Type*} {I : Finset ι} {m : ι → Mass} (h : ∀ i ∈ I, FiniteOn (m i) s) :
    FiniteOn (∑ i ∈ I, m i) s :=
  Finset.sum_induction _ (fun m => FiniteOn m s) (fun _ _ => add) zero h

end FiniteOn

@[simp] lemma eval_zero (s : Set ℂ) : (0 : Mass).eval s = 0 := by simp [eval]

@[simp] lemma eval_ofMeasure (σ : Measure ℂ) (s : Set ℂ) :
    (ofMeasure σ).eval s = σ.real s := by simp [eval]

@[simp] lemma eval_neg (μ : Mass) (s : Set ℂ) : (-μ).eval s = -μ.eval s := by simp [eval]

lemma eval_add (hμ : μ.total s < ⊤) (hν : ν.total s < ⊤) :
    (μ + ν).eval s = μ.eval s + ν.eval s := by
  obtain ⟨h₁, h₂⟩ := total_lt_top.mp hμ
  obtain ⟨h₃, h₄⟩ := total_lt_top.mp hν
  simp only [eval, pos_add, neg_add, measureReal_add_apply h₁.ne h₃.ne,
    measureReal_add_apply h₂.ne h₄.ne]
  abel

lemma eval_sub (hμ : μ.total s < ⊤) (hν : ν.total s < ⊤) :
    (μ - ν).eval s = μ.eval s - ν.eval s := by
  rw [sub_def, eval_add hμ (by simpa), eval_neg, sub_eq_add_neg]

@[simp] lemma eval_smul (r : ℝ) (μ : Mass) (s : Set ℂ) : (r • μ).eval s = r * μ.eval s := by
  rw [smul_def]
  split
  · simp [eval, Measure.real, ENNReal.toReal_ofReal ‹0 ≤ r›, mul_sub]
  · have : 0 ≤ -r := by linarith
    simp [eval, Measure.real, ENNReal.toReal_ofReal this, mul_sub]
    abel

lemma abs_eval_le (h : μ.total s < ⊤) : |μ.eval s| ≤ μ.total.real s := by
  obtain ⟨h₁, h₂⟩ := total_lt_top.mp h
  rw [eval, total, measureReal_add_apply h₁.ne h₂.ne]
  simpa [abs_of_nonneg measureReal_nonneg] using abs_sub_le (μ.pos.real s) 0 (μ.neg.real s)

lemma total_lt_top_sum {ι : Type*} {I : Finset ι} {m : ι → Mass}
    (h : ∀ i ∈ I, (m i).total s < ⊤) : (∑ i ∈ I, m i).total s < ⊤ :=
  Finset.sum_induction _ (fun μ : Mass => μ.total s < ⊤)
    (fun _ _ h₁ h₂ => by rw [total_add, Measure.add_apply]; exact ENNReal.add_lt_top.mpr ⟨h₁, h₂⟩)
    (by simp) h

lemma eval_sum {ι : Type*} {I : Finset ι} {m : ι → Mass}
    (h : ∀ i ∈ I, (m i).total s < ⊤) : (∑ i ∈ I, m i).eval s = ∑ i ∈ I, (m i).eval s := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, eval_add h.1 (total_lt_top_sum h.2), ih h.2,
      Finset.sum_insert hi]

lemma eval_restrict (μ : Mass) (s : Set ℂ) (ht : MeasurableSet t) :
    (μ.restrict s).eval t = μ.eval (t ∩ s) := by
  simp [eval, Measure.real, Measure.restrict_apply ht]

lemma eval_map (μ : Mass) {f : ℂ → ℂ} (hf : Measurable f) (ht : MeasurableSet t) :
    (μ.map f).eval t = μ.eval (f ⁻¹' t) := by
  have e (σ : Measure ℂ) := mapMeasure_eq (σ := σ) hf.aemeasurable
  simp [eval, Measure.real, e, Measure.map_apply hf ht]

variable {f : ℂ → ℝ}

@[simp] lemma integral_zero (f : ℂ → ℝ) : (0 : Mass).integral f = 0 := by simp [integral]

@[simp] lemma integral_ofMeasure (σ : Measure ℂ) (f : ℂ → ℝ) :
    (ofMeasure σ).integral f = ∫ z, f z ∂σ := by simp [integral]

@[simp] lemma integral_neg (μ : Mass) (f : ℂ → ℝ) :
    (-μ).integral f = -μ.integral f := by simp [integral]

lemma integral_add (hμ : Integrable f μ.total) (hν : Integrable f ν.total) :
    (μ + ν).integral f = μ.integral f + ν.integral f := by
  rw [total, integrable_add_measure] at hμ hν
  simp only [integral, pos_add, neg_add, integral_add_measure hμ.1 hν.1,
    integral_add_measure hμ.2 hν.2]
  abel

@[simp] lemma integral_smul (r : ℝ) (μ : Mass) (f : ℂ → ℝ) :
    (r • μ).integral f = r * μ.integral f := by
  rw [smul_def]
  split
  · simp [integral, integral_smul_measure, ENNReal.toReal_ofReal ‹0 ≤ r›, mul_sub]
  · have : 0 ≤ -r := by linarith
    simp [integral, integral_smul_measure, ENNReal.toReal_ofReal this, mul_sub]
    abel

lemma FiniteOn.integrable (h : μ.FiniteOn s) (hf : Continuous f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ s) : Integrable f μ.total := by
  let : IsFiniteMeasure (μ.total.restrict (tsupport f)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact h.total hc hs⟩
  exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).mp
    (hf.integrable_of_hasCompactSupport hc)

end Mass
end BSD.P3.Potential

end
end OAI.NumberTheory.BirchSwinnertonDyer
