module

public import OAI.NumberTheory.Langlands.ERealDefs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Elementary properties of upper-integrable functions
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Langlands

open _root_.MeasureTheory Filter
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {f g : α → EReal}

@[simp] theorem eIntegral_zero (μ : Measure α) :
    eIntegral μ (fun _ => 0) = 0 := by
  simp [eIntegral]

theorem eIntegral_mono_ae (h : f ≤ᵐ[μ] g) :
    eIntegral μ f ≤ eIntegral μ g := by
  unfold eIntegral
  rw [sub_eq_add_neg, sub_eq_add_neg]
  refine add_le_add ?_ (EReal.neg_le_neg_iff.mpr ?_) <;>
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (lintegral_mono_ae <| h.mono fun x hx => EReal.toENNReal_le_toENNReal (by simpa using hx))

theorem eIntegral_mono (h : f ≤ g) :
    eIntegral μ f ≤ eIntegral μ g :=
  eIntegral_mono_ae (ae_of_all μ h)


theorem eIntegral_congr_ae (h : f =ᵐ[μ] g) :
    eIntegral μ f = eIntegral μ g :=
  le_antisymm (eIntegral_mono_ae h.le) (eIntegral_mono_ae h.ge)

theorem UpperIntegrable.mono (hg : UpperIntegrable g μ)
    (hf : AEMeasurable f μ) (h : f ≤ᵐ[μ] g) : UpperIntegrable f μ :=
  ⟨hf, lt_of_le_of_lt
    (lintegral_mono_ae <| h.mono fun _ hx => EReal.toENNReal_le_toENNReal hx) hg.2⟩

theorem UpperIntegrable.congr (hf : UpperIntegrable f μ)
    (h : f =ᵐ[μ] g) : UpperIntegrable g μ :=
  hf.mono (hf.1.congr h) h.ge

theorem upperIntegrable_zero : UpperIntegrable (fun _ => 0) μ :=
  ⟨aemeasurable_const, by simp⟩

theorem UpperIntegrable.add (hf : UpperIntegrable f μ)
    (hg : UpperIntegrable g μ) : UpperIntegrable (fun x => f x + g x) μ := by
  refine ⟨hf.1.add hg.1, lt_of_le_of_lt ?_ (ENNReal.add_lt_top.mpr ⟨hf.2, hg.2⟩)⟩
  rw [← lintegral_add_left' hf.1.ereal_toENNReal]
  exact lintegral_mono fun _ => EReal.toENNReal_add_le

theorem UpperIntegrable.ae_ne_top (hf : UpperIntegrable f μ) :
    ∀ᵐ x ∂μ, f x ≠ ⊤ :=
  (ae_lt_top' hf.1.ereal_toENNReal hf.2.ne).mono fun _ hx =>
    EReal.toENNReal_ne_top_iff.mp hx.ne

theorem UpperIntegrable.eIntegral_ne_top (hf : UpperIntegrable f μ) :
    eIntegral μ f ≠ ⊤ := by
  rw [eIntegral, sub_eq_add_neg]
  exact EReal.add_ne_top (EReal.coe_ennreal_eq_top_iff.not.mpr hf.2.ne) (by simp)

private theorem cross_le {p q n m : ℝ≥0∞} (hq : q < ⊤) :
    (p : EReal) - n ≤ q - m ↔ p + m ≤ q + n := by
  rw [EReal.le_sub_iff_add_le (.inl <| EReal.coe_ennreal_ne_bot _)
      (.inr <| EReal.coe_ennreal_eq_top_iff.not.mpr hq.ne), sub_eq_add_neg, add_right_comm,
    ← sub_eq_add_neg, EReal.sub_le_iff_le_add (.inl <| EReal.coe_ennreal_ne_bot _)
      (.inr <| EReal.coe_ennreal_ne_bot _), ← EReal.coe_ennreal_add, ← EReal.coe_ennreal_add,
    EReal.coe_ennreal_le_coe_ennreal_iff]

private theorem cross_eq {p q n m : ℝ≥0∞} (hp : p < ⊤) (hq : q < ⊤) :
    (p : EReal) - n = q - m ↔ p + m = q + n := by
  rw [le_antisymm_iff, cross_le hq, cross_le hp, ← le_antisymm_iff]

private theorem split_val (x : EReal) :
    (x.toENNReal : EReal) - (-x).toENNReal = x := by
  rw [EReal.coe_toENNReal_eq_max, EReal.coe_toENNReal_eq_max]
  rcases le_total x 0 with h|h
  · rw [max_eq_left h, max_eq_right (by simpa), zero_sub, neg_neg]
  · rw [max_eq_right h, max_eq_left (by simpa), sub_zero]

theorem UpperIntegrable.eIntegral_eq_of_sub (hf : UpperIntegrable f μ)
    {p n : α → ℝ≥0∞} (hp : AEMeasurable p μ) (hp' : (∫⁻ x, p x ∂μ) < ⊤)
    (h : ∀ᵐ x ∂μ, f x = (p x : EReal) - n x) :
    eIntegral μ f = ↑(∫⁻ x, p x ∂μ) - ↑(∫⁻ x, n x ∂μ) := by
  rw [eIntegral, cross_eq hf.2 hp', ← lintegral_add_left' hf.1.ereal_toENNReal,
    ← lintegral_add_left' hp]
  refine lintegral_congr_ae ?_
  filter_upwards [h, hf.ae_ne_top, ae_lt_top' hp hp'.ne] with x he hfx hpx
  exact (cross_eq (EReal.toENNReal_ne_top_iff.mpr hfx).lt_top hpx).mp
    ((split_val _).trans he)

private theorem add_val (p n q m : ℝ≥0∞) :
    (↑(p + q) : EReal) - ↑(n + m) = (p - n) + (q - m : EReal) := by
  rw [EReal.coe_ennreal_add, EReal.coe_ennreal_add]
  exact EReal.add_sub_add_comm (.inl <| EReal.coe_ennreal_ne_bot _)
    (.inr <| EReal.coe_ennreal_ne_bot _)

theorem eIntegral_add (hf : UpperIntegrable f μ) (hg : UpperIntegrable g μ) :
    eIntegral μ (fun x => f x + g x) = eIntegral μ f + eIntegral μ g := by
  conv_rhs => unfold eIntegral
  rw [← add_val, ← lintegral_add_left' hf.1.ereal_toENNReal,
    ← lintegral_add_left' (show AEMeasurable (fun x => -f x) μ from hf.1.neg).ereal_toENNReal]
  refine (hf.add hg).eIntegral_eq_of_sub
    ?_ ?_ (ae_of_all μ fun x => ?_)
  · exact hf.1.ereal_toENNReal.add hg.1.ereal_toENNReal
  · rw [lintegral_add_left' hf.1.ereal_toENNReal]
    exact ENNReal.add_lt_top.mpr ⟨hf.2, hg.2⟩
  · rw [add_val, split_val, split_val]

theorem UpperIntegrable.neg (hf : UpperIntegrable f μ) :
    LowerIntegrable (fun x => -f x) μ :=
  ⟨hf.1.neg, by simpa using hf.2⟩

theorem LowerIntegrable.neg (hf : LowerIntegrable f μ) :
    UpperIntegrable (fun x => -f x) μ :=
  ⟨hf.1.neg, hf.2⟩

theorem LowerIntegrable.ae_ne_bot (hf : LowerIntegrable f μ) :
    ∀ᵐ x ∂μ, f x ≠ ⊥ := by
  simpa using hf.neg.ae_ne_top

theorem UpperIntegrable.eIntegral_neg (hf : UpperIntegrable f μ) :
    eIntegral μ (fun x => -f x) = -eIntegral μ f := by
  rw [eIntegral, eIntegral, EReal.neg_sub (.inl <| EReal.coe_ennreal_ne_bot _)
    (.inl <| EReal.coe_ennreal_eq_top_iff.not.mpr hf.2.ne), add_comm, sub_eq_add_neg]
  simp_rw [neg_neg]

theorem LowerIntegrable.eIntegral_neg (hf : LowerIntegrable f μ) :
    eIntegral μ (fun x => -f x) = -eIntegral μ f := by
  simpa using congrArg Neg.neg hf.neg.eIntegral_neg.symm

theorem LowerIntegrable.eIntegral_ne_bot (hf : LowerIntegrable f μ) :
    eIntegral μ f ≠ ⊥ := by
  simpa [hf.eIntegral_neg] using hf.neg.eIntegral_ne_top

theorem UpperIntegrable.sub (hf : UpperIntegrable f μ) (hg : LowerIntegrable g μ) :
    UpperIntegrable (fun x => f x - g x) μ :=
  hf.add hg.neg

theorem eIntegral_sub (hf : UpperIntegrable f μ) (hg : LowerIntegrable g μ) :
    eIntegral μ (fun x => f x - g x) = eIntegral μ f - eIntegral μ g :=
  (eIntegral_add hf hg.neg).trans (congrArg _ hg.eIntegral_neg)

private theorem neg_add_ae (hf : LowerIntegrable f μ) (hg : LowerIntegrable g μ) :
    (fun x => -(f x + g x)) =ᵐ[μ] fun x => -f x + -g x := by
  filter_upwards [hf.ae_ne_bot, hg.ae_ne_bot] with x hfx hgx
  exact EReal.neg_add (.inl hfx) (.inr hgx)

theorem LowerIntegrable.add (hf : LowerIntegrable f μ) (hg : LowerIntegrable g μ) :
    LowerIntegrable (fun x => f x + g x) μ :=
  ⟨hf.1.add hg.1, ((hf.neg.add hg.neg).congr (neg_add_ae hf hg).symm).2⟩

theorem eIntegral_add_lower (hf : LowerIntegrable f μ) (hg : LowerIntegrable g μ) :
    eIntegral μ (fun x => f x + g x) = eIntegral μ f + eIntegral μ g := by
  apply neg_injective
  rw [← (hf.add hg).eIntegral_neg, eIntegral_congr_ae (neg_add_ae hf hg),
    eIntegral_add hf.neg hg.neg, hf.eIntegral_neg, hg.eIntegral_neg,
    EReal.neg_add (.inl hf.eIntegral_ne_bot) (.inr hg.eIntegral_ne_bot)]
  rfl

theorem UpperIntegrable.real_mul (hf : UpperIntegrable f μ) {r : ℝ} (hr : 0 ≤ r) :
    UpperIntegrable (fun x => ↑r * f x) μ := by
  refine ⟨aemeasurable_const.mul hf.1, ?_⟩
  simp_rw [EReal.toENNReal_mul (EReal.coe_nonneg.mpr hr), EReal.real_coe_toENNReal]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2

theorem eIntegral_real_mul (μ : Measure α) {r : ℝ} (hr : 0 ≤ r) (f : α → EReal) :
    eIntegral μ (fun x => ↑r * f x) = ↑r * eIntegral μ f := by
  have hp := EReal.coe_nonneg.mpr hr
  have hq := EReal.toENNReal_ne_top_iff.mpr (EReal.coe_ne_top r)
  unfold eIntegral
  simp_rw [← mul_neg, EReal.toENNReal_mul hp, lintegral_const_mul' _ _ hq, EReal.coe_ennreal_mul,
    EReal.coe_toENNReal hp, EReal.mul_sub_of_nonneg_of_ne_top hp (EReal.coe_ne_top _)]

theorem eIntegral_smul_measure {c : ℝ≥0∞} (hc : c ≠ ⊤) (f : α → EReal) :
    eIntegral (c • μ) f = (c : EReal) * eIntegral μ f := by
  have h : 0 ≤ (c : EReal) := by positivity
  simp only [eIntegral, lintegral_smul_measure, smul_eq_mul, EReal.coe_ennreal_mul,
    EReal.mul_sub_of_nonneg_of_ne_top h (EReal.coe_ennreal_eq_top_iff.not.mpr hc)]

theorem _root_.OAI.NumberTheory.Langlands.MeasureTheory.Integrable.upperIntegrable
    {F : α → ℝ} (hf : Integrable F μ) : UpperIntegrable (fun x => ↑(F x)) μ :=
  ⟨measurable_coe_real_ereal.comp_aemeasurable hf.aestronglyMeasurable.aemeasurable,
    (lintegral_ofReal_le_lintegral_enorm F).trans_lt hf.2⟩

theorem _root_.OAI.NumberTheory.Langlands.MeasureTheory.Integrable.lowerIntegrable
    {F : α → ℝ} (hf : Integrable F μ) : LowerIntegrable (fun x => ↑(F x)) μ := by
  simpa using hf.neg.upperIntegrable.neg

theorem eIntegral_coe {F : α → ℝ} (hf : Integrable F μ) :
    eIntegral μ (fun x => ↑(F x)) = ↑(∫ x, F x ∂μ) := by
  have hp := EReal.coe_toReal
    (EReal.coe_ennreal_eq_top_iff.not.mpr hf.upperIntegrable.2.ne)
    (EReal.coe_ennreal_ne_bot _)
  have hn := EReal.coe_toReal
    (EReal.coe_ennreal_eq_top_iff.not.mpr hf.lowerIntegrable.2.ne)
    (EReal.coe_ennreal_ne_bot _)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf,
    eIntegral, ← hp, ← hn, EReal.coe_sub]
  simp only [EReal.toReal_coe_ennreal, ← EReal.coe_neg, EReal.real_coe_toENNReal]

theorem eIntegral_indicator {s : Set α} (hs : MeasurableSet s) (f : α → EReal) :
    eIntegral μ (s.indicator f) = eIntegral (μ.restrict s) f := by
  rw [eIntegral, eIntegral, ← lintegral_indicator hs, ← lintegral_indicator hs]
  congr 2 <;> congr 1 <;> funext x <;> by_cases hx : x ∈ s <;> simp [hx]

theorem eIntegral_const (μ : Measure α) (c : EReal) :
    eIntegral μ (fun _ => c) = c * ↑(μ Set.univ) := by
  simp only [eIntegral, lintegral_const, EReal.coe_ennreal_mul, EReal.coe_toENNReal_eq_max]
  rcases le_total c 0 with h|h
  · rw [max_eq_left h, max_eq_right (by simpa), zero_mul, neg_mul, zero_sub, neg_neg]
  · rw [max_eq_right h, max_eq_left (by simpa), zero_mul, sub_zero]

theorem eIntegral_indicator_const {s : Set α} (hs : MeasurableSet s) (c : EReal) :
    eIntegral μ (s.indicator (fun _ => c)) = c * ↑(μ s) := by
  rw [eIntegral_indicator hs, eIntegral_const, Measure.restrict_apply_univ]

theorem eIntegral_nonpos_eq (h : ∀ᵐ x ∂μ, f x ≤ 0) :
    eIntegral μ f = -↑(∫⁻ x, (-f x).toENNReal ∂μ) := by
  have : (fun x => (f x).toENNReal) =ᵐ[μ] fun _ => 0 :=
    h.mono fun _ hx => EReal.toENNReal_of_nonpos hx
  rw [eIntegral, lintegral_congr_ae this, lintegral_zero, EReal.coe_ennreal_zero, zero_sub]

theorem eIntegral_map {β : Type*} [MeasurableSpace β] {g : α → β} {f : β → EReal}
    (hf : AEMeasurable f (Measure.map g μ)) (hg : AEMeasurable g μ) :
    eIntegral (Measure.map g μ) f = eIntegral μ (fun x => f (g x)) := by
  have hn : AEMeasurable (fun y => -f y) (Measure.map g μ) := hf.neg
  rw [eIntegral, lintegral_map' hf.ereal_toENNReal hg,
    lintegral_map' hn.ereal_toENNReal hg]
  rfl

theorem eIntegral_add_measure (μ ν : Measure α) (f : α → EReal) :
    eIntegral (μ + ν) f = eIntegral μ f + eIntegral ν f := by
  simp only [eIntegral, lintegral_add_measure]
  exact add_val ..

end OAI.NumberTheory.Langlands
