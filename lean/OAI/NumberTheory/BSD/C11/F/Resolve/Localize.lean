module

public import OAI.NumberTheory.BSD.Prob.Degree.SplitsDensity

/-!
An elementary localization lemma: if a finitely additive event function
is bounded above by a constant times the integral cost of approximating
a fixed integrable function by any constant on each event, it is
nonpositive. Proof by approximation by simple functions.
-/

set_option autoImplicit false

public section

open Set Filter MeasureTheory

namespace OAI.NumberTheory.BSD.EventAdditive

variable {α : Type*} [MeasurableSpace α] {d e : Set α → ℝ}
variable {μ : Measure α} {f : α → ℝ}

lemma neg (h : EventAdditive d) : EventAdditive (fun s => -d s) :=
  fun _ _ hs ht hd => by dsimp only; rw [h hs ht hd, neg_add]

lemma add (h : EventAdditive d) (k : EventAdditive e) :
    EventAdditive (fun s => d s + e s) :=
  fun _ _ hs ht hd => by dsimp only; rw [h hs ht hd, k hs ht hd]; exact add_add_add_comm ..

lemma sub (h : EventAdditive d) (k : EventAdditive e) :
    EventAdditive (fun s => d s - e s) :=
  h.add k.neg

lemma setIntegral (hf : Integrable f μ) : EventAdditive (fun s => ∫ a in s, f a ∂μ) :=
  fun _ _ _ ht hd => setIntegral_union hd ht hf.integrableOn hf.integrableOn

variable [IsFiniteMeasure μ]

/-- Localization via finite partitions. -/
lemma localize (h : EventAdditive d) (K : ℝ) (hf : Integrable f μ)
    (hcost : ∀ {s}, MeasurableSet s → ∀ r : ℝ, d s ≤ K * ∫ a in s, |f a - r| ∂μ)
    {s : Set α} (hs : MeasurableSet s) : d s ≤ 0 := by
  classical
  have hsimp (g : SimpleFunc α ℝ) : d s ≤ K * ∫ a in s, |f a - g a| ∂μ := by
    induction g using SimpleFunc.induction' generalizing s with
    | const r => exact hcost hs r
    | @pcw g₁ g₂ t ht h₁ h₂ =>
      set g := SimpleFunc.piecewise t ht g₁ g₂
      rw [← integral_inter_add_sdiff ht
        ((hf.sub' g.integrable_of_isFiniteMeasure).abs.integrableOn), mul_add]
      have he := h (hs.inter ht) (hs.diff ht) (by exact disjoint_inf_sdiff)
      rw [inter_union_sdiff] at he
      rw [he]
      refine (add_le_add (h₁ (hs.inter ht)) (h₂ (hs.diff ht))).trans_eq ?_
      congr 1
      · congr 1
        exact setIntegral_congr_fun (hs.inter ht) fun a ha => by
          simp only [g, SimpleFunc.piecewise_apply, ite_eq_left ha.2]
      · congr 1
        exact setIntegral_congr_fun (hs.diff ht) fun a ha => by
          simp only [g, SimpleFunc.piecewise_apply, ite_eq_right ha.2]
  obtain ⟨f', hm, he⟩ := hf.aemeasurable
  have htend := tendsto_integral_norm_approxOn_sub hm
    ((hf.congr he).integrableOn (s := s))
  rw [← mul_zero K]
  refine ge_of_tendsto' (htend.const_mul K) fun n => ?_
  generalize SimpleFunc.approxOn f' hm (range f' ∪ {0}) 0 (by simp) n = g
  refine (hsimp g).trans_eq ?_
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae he] with a ha
  rw [ha, Real.norm_eq_abs, abs_sub_comm]

lemma localize_le (h : EventAdditive d) (k : EventAdditive e)
    (K : ℝ) (hf : Integrable f μ)
    (hcost : ∀ {s}, MeasurableSet s → ∀ r : ℝ,
      d s ≤ e s + K * ∫ a in s, |f a - r| ∂μ)
    {s : Set α} (hs : MeasurableSet s) : d s ≤ e s := by
  rw [← sub_nonpos]
  exact (h.sub k).localize K hf (fun hs r => sub_le_iff_le_add'.mpr (hcost hs r)) hs

lemma localize_le_integral (h : EventAdditive d) {g : α → ℝ} (hg : Integrable g μ)
    (K : ℝ) (hf : Integrable f μ)
    (hcost : ∀ {s}, MeasurableSet s → ∀ r : ℝ,
      d s ≤ ∫ a in s, g a + K * |f a - r| ∂μ)
    {s : Set α} (hs : MeasurableSet s) : d s ≤ ∫ a in s, g a ∂μ := by
  refine h.localize_le (setIntegral hg) K hf (fun hs r => (hcost hs r).trans_eq ?_) hs
  rw [integral_add hg.integrableOn
    (((hf.sub' (integrable_const r)).abs.const_mul K).integrableOn), integral_const_mul]

end OAI.NumberTheory.BSD.EventAdditive
