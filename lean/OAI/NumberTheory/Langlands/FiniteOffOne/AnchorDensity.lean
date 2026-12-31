module

public import OAI.NumberTheory.Langlands.FiniteOffOne
import Mathlib.Topology.UrysohnsLemma

/-!
# Positive density on the puncture
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Set

lemma FiniteOffOne.exists_pos {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [One X] {μ : Measure X} (h : FiniteOffOne μ) :
    ∃ f : X → ℝ, Continuous f ∧ 0 ≤ f ∧ (∀ x, x ≠ 1 → 0 < f x) ∧ Integrable f μ := by
  let S : Set X := {1}ᶜ
  have : LocallyCompactSpace S := isOpen_compl_singleton.locallyCompactSpace
  let K (n : ℕ) := Subtype.val '' compactCovering S n
  let r (n : ℕ) := (1/2 : ℝ)^n
  have hr (n) : 0 < r n := by unfold r; positivity
  have sum : Summable r := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have one (n : ℕ) : ∃ g : X → ℝ, Continuous g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ x ∈ K n, 0 < g x) ∧ (∀ x, ‖g x‖ ≤ r n) ∧
      (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≤ ENNReal.ofReal (r n) := by
    have k : IsCompact (K n) := (isCompact_compactCovering ..).image continuous_subtype_val
    have off : 1 ∉ K n := by rintro ⟨⟨_,hx⟩,_,rfl⟩; exact hx rfl
    obtain ⟨U,u,c,l⟩ := exists_mem_nhds_isClosed_subset
      (k.isClosed.isOpen_compl.mem_nhds off)
    obtain ⟨b,on,o,s,e⟩ := exists_continuous_one_zero_of_isCompact k c
      (disjoint_left.mpr fun _ xm xu => l xu xm)
    have i := h.integrable b.continuous s (notMem_tsupport_iff_eventuallyEq.mpr
      (Filter.eventually_of_mem u o))
    let p := 1 + ∫ x, b x ∂μ
    have pp : 1 ≤ p := le_add_of_nonneg_right (integral_nonneg fun x => (e x).1)
    have p0 : 0 < p := lt_of_lt_of_le zero_lt_one pp
    let a := r n / p
    have a0 : 0 < a := div_pos (hr n) p0
    have bd (x : ℝ) (hx : x ≤ p) : a * x ≤ r n :=
      calc
        _ ≤ a * p := mul_le_mul_of_nonneg_left hx a0.le
        _ = _ := div_mul_cancel₀ _ p0.ne'
    have n0 (x) := mul_nonneg a0.le (e x).1
    refine ⟨fun x => a * b x, continuous_const.mul b.continuous, n0, ?_, ?_, ?_⟩
    · intro x hx; simpa [on hx] using a0
    · intro x
      rw [Real.norm_of_nonneg (n0 x)]
      exact bd _ ((e x).2.trans pp)
    · rw [← ofReal_integral_eq_lintegral_ofReal (i.const_mul a)
        (Filter.Eventually.of_forall n0), integral_const_mul]
      exact ENNReal.ofReal_le_ofReal (bd _ (le_add_of_nonneg_left zero_le_one))
  choose g c l pos bd b using one
  have cg := continuous_tsum c sum bd
  have sg (x) := sum.of_norm_bounded (fun n => bd n x)
  have l' (x) : 0 ≤ ∑' n, g n x := tsum_nonneg (fun n => l n x)
  refine ⟨_,cg,l',?_, cg.aestronglyMeasurable, ?_⟩
  · intro x hx
    obtain ⟨n,m⟩ := exists_mem_compactCovering (⟨x,hx⟩ : S)
    exact (pos n x ⟨_,m,rfl⟩).trans_le ((sg x).le_tsum n fun j _ => l j x)
  · rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall l')]
    simp_rw [fun x => ENNReal.ofReal_tsum_of_nonneg (fun n => l n x) (sg x)]
    rw [lintegral_tsum (fun n => (c n).measurable.ennreal_ofReal.aemeasurable)]
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum b) ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (hr n).le) sum]
    exact ENNReal.ofReal_lt_top

end OAI.NumberTheory.Langlands
