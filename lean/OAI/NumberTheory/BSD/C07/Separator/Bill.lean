module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Outer integral cost bounds and recurring-point selection. -/

public section

namespace OAI.NumberTheory.BSD.Separator

open MeasureTheory Filter
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The outer integral is at most `c`. We use a witness to avoid measurability needs
when lowering a cost. -/
@[expose]
def Bill (μ : Measure X) (f : X → ℝ≥0∞) (c : ℝ≥0∞) : Prop :=
  ∃ g, f ≤ᵐ[μ] g ∧ AEMeasurable g μ ∧ (∫⁻ x, g x ∂μ) ≤ c

namespace Bill

variable {f f' : X → ℝ≥0∞} {c c' : ℝ≥0∞}

theorem mono (h : Bill μ f c) (hf : f' ≤ᵐ[μ] f) (hc : c ≤ c') : Bill μ f' c' := by
  obtain ⟨g,hfg,hg,hi⟩ := h
  exact ⟨g,hf.trans hfg,hg,hi.trans hc⟩

theorem relax (h : Bill μ f c) (hc : c ≤ c') : Bill μ f c' :=
  h.mono EventuallyEq.rfl.le hc

theorem of_meas (h : AEMeasurable f μ) (hi : (∫⁻ x, f x ∂μ) ≤ c) : Bill μ f c :=
  ⟨f, EventuallyEq.rfl.le, h, hi⟩

theorem const : Bill μ (fun _ => c) (c * μ Set.univ) :=
  of_meas aemeasurable_const (lintegral_const c).le

theorem add (h : Bill μ f c) (h' : Bill μ f' c') :
    Bill μ (fun x => f x + f' x) (c + c') := by
  obtain ⟨g,hfg,hg,hi⟩ := h
  obtain ⟨g',hfg',hg',hi'⟩ := h'
  refine ⟨_, ?_, hg.add hg', ?_⟩
  · filter_upwards [hfg,hfg'] with _ h h' using add_le_add h h'
  · exact (lintegral_add_left' hg _).le.trans (add_le_add hi hi')

theorem scale (d : ℝ≥0∞) (h : Bill μ f c) : Bill μ (fun x => d * f x) (d * c) := by
  obtain ⟨g,hfg,hg,hi⟩ := h
  refine ⟨_, ?_, hg.const_mul d, ?_⟩
  · filter_upwards [hfg] with _ h using mul_le_mul_right h d
  · exact (lintegral_const_mul'' _ hg).le.trans (mul_le_mul_right hi d)

theorem sum {ι : Type*} (s : Finset ι) {f : ι → X → ℝ≥0∞} {c : ι → ℝ≥0∞}
    (h : ∀ i, Bill μ (f i) (c i)) :
    Bill μ (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (μ := μ) (c := 0))
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

/-- Choose a test point where the sequence of costs is frequently cheap. -/
theorem select {f : ℕ → X → ℝ≥0∞} {P : X → Prop}
    (h : ∃ᶠ n in atTop, Bill μ (f n) c) (hc : c < c' * μ Set.univ)
    (hP : ∀ᵐ x ∂μ, P x) :
    ∃ x, P x ∧ ∃ᶠ n in atTop, f n x < c' := by
  classical
  have (n : ℕ) : ∃ g, f n ≤ᵐ[μ] g ∧ AEMeasurable g μ ∧
      (Bill μ (f n) c → (∫⁻ x, g x ∂μ) ≤ c) := by
    by_cases hb : Bill μ (f n) c
    · obtain ⟨g,h₁,h₂,h₃⟩ := hb
      exact ⟨g,h₁,h₂,fun _ => h₃⟩
    · exact ⟨fun _ => ⊤, Eventually.of_forall fun _ => le_top, aemeasurable_const,
        fun h => (hb h).elim⟩
  choose g hfg hg hi using this
  by_contra! hn
  apply hc.not_ge
  calc c' * μ Set.univ
      = ∫⁻ _x, c' ∂μ := (lintegral_const _).symm
    _ ≤ ∫⁻ x, liminf (fun n => g n x) atTop ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hP, ae_all_iff.2 hfg] with x hx hx'
      exact le_liminf_of_le (h := (hn x hx).mono fun n h => h.trans (hx' n))
    _ ≤ _ := (lintegral_liminf_le' hg).trans
      (liminf_le_of_frequently_le (h.mono fun n => hi n))

end Bill

end OAI.NumberTheory.BSD.Separator
