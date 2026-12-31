module

public import OAI.NumberTheory.Langlands.ERealIntegral
public import OAI.MeasureTheory.Langlands.AddsTo

/-!
# Lower-integrable costs

`Accrues μ f v`: cost `f` integrates to `v` (possibly +∞) and negative
part integrable. A compositional calculus to integrate inequalities.
-/

@[expose] public section

namespace OAI.MeasureTheory.Langlands

open NumberTheory.Langlands

open _root_.MeasureTheory

variable {α : Type*} [MeasurableSpace α]

/-- The cost `f` integrates to `v`; negative part integrable. -/
structure Accrues (μ : Measure α) (f : α → EReal) (v : EReal) : Prop where
  lower : LowerIntegrable f μ
  eq : eIntegral μ f = v

namespace Accrues

variable {μ : Measure α} {f g : α → EReal} {v w : EReal}

theorem of_lower (h : LowerIntegrable f μ) : Accrues μ f (eIntegral μ f) :=
  ⟨h, rfl⟩

theorem of_upper (h : UpperIntegrable f μ) : Accrues μ (fun x => -f x) (-eIntegral μ f) :=
  ⟨h.neg, h.eIntegral_neg⟩

theorem coe {f : α → ℝ} (h : Integrable f μ) :
    Accrues μ (fun x => ↑(f x)) (↑(∫ x, f x ∂μ)) :=
  ⟨h.lowerIntegrable, eIntegral_coe h⟩

theorem zero (μ : Measure α) : Accrues μ (fun _ => 0) 0 := by
  simpa using coe (f := fun _ => 0) (μ := μ) (integrable_zero ..)

theorem ne_bot (h : Accrues μ f v) : v ≠ ⊥ := h.eq ▸ h.lower.eIntegral_ne_bot

theorem congr_ae (h : Accrues μ f v) (e : f =ᵐ[μ] g) : Accrues μ g v := by
  refine ⟨?_, (eIntegral_congr_ae e).symm.trans h.eq⟩
  simpa using (h.lower.neg.congr e.neg).neg

theorem mono_ae (h : Accrues μ f v) (k : Accrues μ g w) (e : f ≤ᵐ[μ] g) :
    v ≤ w := by
  rw [← h.eq, ← k.eq]
  exact eIntegral_mono_ae e

theorem mono (h : Accrues μ f v) (k : Accrues μ g w) (e : f ≤ g) : v ≤ w :=
  h.mono_ae k (ae_of_all _ e)

theorem nonneg (h : Accrues μ f v) (e : ∀ x, 0 ≤ f x) : 0 ≤ v :=
  (zero μ).mono h e

theorem add (h : Accrues μ f v) (k : Accrues μ g w) :
    Accrues μ (fun x => f x + g x) (v + w) := by
  rw [← h.eq, ← k.eq]
  exact ⟨h.lower.add k.lower, eIntegral_add_lower h.lower k.lower⟩

theorem mul (h : Accrues μ f v) {r : ℝ} (hr : 0 ≤ r) :
    Accrues μ (fun x => ↑r * f x) (↑r * v) := by
  refine ⟨?_, by rw [eIntegral_real_mul μ hr, h.eq]⟩
  simpa only [mul_neg, neg_neg] using (h.lower.neg.real_mul hr).neg

theorem finsetSum {ι : Type*} (s : Finset ι) {f : ι → α → EReal} {v : ι → EReal}
    (h : ∀ i ∈ s, Accrues μ (f i) (v i)) :
    Accrues μ (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using zero μ
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih (fun _ hj => h _ (Finset.mem_insert_of_mem hj)))

theorem const (μ : Measure α) [IsFiniteMeasure μ] (a : ℝ) :
    Accrues μ (fun _ => ↑a) (↑(μ.real Set.univ * a)) := by
  simpa only [integral_const, smul_eq_mul] using coe (integrable_const (μ := μ) a)

theorem of_nonneg (h : AEMeasurable f μ) (hn : ∀ᵐ x ∂μ, 0 ≤ f x) :
    Accrues μ f (↑(∫⁻ x, (f x).toENNReal ∂μ)) := by
  have e : (∫⁻ x, (-f x).toENNReal ∂μ) = 0 := by
    rw [← lintegral_zero (μ := μ)]
    exact lintegral_congr_ae (hn.mono fun _ hx =>
      EReal.toENNReal_of_nonpos (by simpa using EReal.neg_le_neg_iff.mpr hx))
  refine ⟨⟨h, by rw [e]; exact ENNReal.zero_lt_top⟩, ?_⟩
  simp [eIntegral, e]

theorem pos (h : Accrues μ f v) (hp : ∀ᵐ x ∂μ, 0 < f x) (hm : μ ≠ 0) : 0 < v := by
  rw [← h.eq, (of_nonneg h.lower.1 (hp.mono fun _ hx => hx.le)).eq, EReal.coe_ennreal_pos]
  apply pos_iff_ne_zero.mpr
  rw [Ne, lintegral_eq_zero_iff' h.lower.1.ereal_toENNReal]
  intro hz
  have := ae_neBot.mpr hm
  obtain ⟨x, hx, he⟩ := (hp.and hz).exists
  apply hx.not_ge
  change (f x).toENNReal = 0 at he
  apply (le_max_right 0 _).trans
  rw [← EReal.coe_toENNReal_eq_max, he, EReal.coe_ennreal_zero]

theorem exists_le (h : Accrues μ f v) [IsFiniteMeasure μ] (hm : μ ≠ 0)
    {p : α → Prop} (hp : ∀ᵐ x ∂μ, p x)
    {a : ℝ} (ha : v ≤ ↑(μ.real Set.univ * a)) :
    ∃ x, p x ∧ f x ≤ ↑a := by
  by_contra! hn
  have h' := h.add (const μ (-a))
  simp only [mul_neg, EReal.coe_neg, ← sub_eq_add_neg] at h'
  exact (EReal.sub_pos.mp (h'.pos (hp.mono fun x hx => EReal.sub_pos.mpr (hn x hx)) hm)).not_ge ha

end Accrues

theorem ereal_coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (↑(∑ i ∈ s, f i) : EReal) = ∑ i ∈ s, ↑(f i) := by
  classical
  induction s using Finset.induction_on <;> simp [*]

theorem AddsTo.accrues {μ : Measure α} {f : α → ℝ} {v : ℝ}
    (h : AddsTo μ f v) : Accrues μ (fun x => ↑(f x)) ↑v := by
  rw [← h.eq]
  exact Accrues.coe h.integrable

namespace Accrues

variable {μ : Measure α} {f g : α → EReal} {v w : EReal}

theorem congr (h : Accrues μ f v) (e : ∀ x, f x = g x) : Accrues μ g v :=
  h.congr_ae (ae_of_all _ e)

theorem unique (h : Accrues μ f v) (k : Accrues μ f w) : v = w :=
  h.eq.symm.trans k.eq

theorem add_measure (h : Accrues μ f v) {ν : Measure α} (k : Accrues ν f w) :
    Accrues (μ + ν) f (v + w) := by
  refine ⟨⟨h.lower.1.add_measure k.lower.1, ?_⟩, by rw [eIntegral_add_measure, h.eq, k.eq]⟩
  rw [lintegral_add_measure]; exact ENNReal.add_lt_top.mpr ⟨h.lower.2,k.lower.2⟩

theorem zero_measure (f : α → EReal) : Accrues 0 f 0 :=
  (zero _).congr_ae (by simp [Filter.EventuallyEq])

theorem finsetSum_measure {ι : Type*} (s : Finset ι) {μ : ι → Measure α} {v : ι → EReal}
    (h : ∀ i ∈ s, Accrues (μ i) f (v i)) :
    Accrues (∑ i ∈ s, μ i) f (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_measure f
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add_measure (ih fun j hj => h j (by simp [hj]))

theorem smul_measure (h : Accrues μ f v) {c : ENNReal} (hc : c ≠ ⊤) :
    Accrues (c • μ) f ((c : EReal) * v) := by
  refine ⟨⟨h.lower.1.smul_measure _, ?_⟩, by rw [eIntegral_smul_measure hc, h.eq]⟩
  rw [lintegral_smul_measure]
  exact ENNReal.mul_lt_top hc.lt_top h.lower.2

variable {β : Type*} [MeasurableSpace β]

theorem of_map {f : β → EReal} {g : α → β} (h : Accrues (μ.map g) f v)
    (hg : AEMeasurable g μ) :
    Accrues μ (fun x => f (g x)) v := by
  refine ⟨⟨h.lower.1.comp_aemeasurable hg, ?_⟩,
    (eIntegral_map h.lower.1 hg).symm.trans h.eq⟩
  exact (lintegral_map' h.lower.1.neg.ereal_toENNReal hg).symm.trans_lt h.lower.2

theorem prod_fst (h : Accrues μ f v) [SFinite μ] (ν : Measure β) [IsFiniteMeasure ν] :
    Accrues (μ.prod ν) (fun z => f z.1) (↑(ν.real Set.univ) * v) := by
  refine of_map ?_ measurable_fst.aemeasurable
  rw [Measure.map_fst_prod]
  rw [Measure.real, EReal.coe_ennreal_toReal (measure_ne_top ν _)]
  exact h.smul_measure (measure_ne_top ν _)

theorem prod_snd (h : Accrues μ f v) [SFinite μ] (ν : Measure β) [IsFiniteMeasure ν] :
    Accrues (ν.prod μ) (fun z => f z.2) (↑(ν.real Set.univ) * v) := by
  refine of_map ?_ measurable_snd.aemeasurable
  rw [Measure.map_snd_prod]
  rw [Measure.real, EReal.coe_ennreal_toReal (measure_ne_top ν _)]
  exact h.smul_measure (measure_ne_top ν _)

end OAI.MeasureTheory.Langlands.Accrues
