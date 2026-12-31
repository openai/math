module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcIntegralPD

/-!
# Integration by parts (first-order, bilinear)

Compact interaction, so that adding the total derivative does
not change a Bochner integral (Calc.IntegralPD).
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open MeasureTheory Filter Topology
open scoped Accelerate FastAdditive
set_option autoImplicit false

variable {E F G H ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f : E → F} {g : E → G} {K : Set E}

-- begin internal

section
variable (B : F →L[ℝ] G →L[ℝ] H) (i : ι)
  (ho : tsupport f ∩ tsupport g ⊆ K)
include ho

private lemma away {x} (hx : x ∉ K) :
    (fun y => B (f y) (g y)) =ᶠ[𝓝 x] (fun _ => 0) ∧
      B (pd i f x) (g x) = 0 ∧ B (f x) (pd i g x) = 0 := by
  by_cases h : x ∈ tsupport f
  · have e : g =ᶠ[𝓝 x] (fun _ => 0) :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h' => hx (ho ⟨h, h'⟩))
    rw [pd_congr i e, e.eq_of_nhds, pd_const, map_zero, map_zero]
    refine ⟨?_, rfl, rfl⟩
    filter_upwards [e] with y hy using by rw [hy, map_zero]
  · have e : f =ᶠ[𝓝 x] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp h
    rw [pd_congr i e, e.eq_of_nhds, pd_const, map_zero]
    refine ⟨?_, rfl, rfl⟩
    filter_upwards [e] with y hy
    rw [hy, map_zero]
    rfl

private lemma current (hc : IsCompact K) (hf : COn 1 f K) (hg : COn 1 g K) :
    ∃ a, HasCompactSupport a ∧ (∀ x, CAt 1 a x) ∧
      ∀ x, pd i a x = B (pd i f x) (g x) + B (f x) (pd i g x) := by
  refine ⟨fun x => B (f x) (g x),
    HasCompactSupport.of_support_subset_isCompact hc
      (fun x hx => by_contra fun h => hx (away B i ho h).1.eq_of_nhds), ?_, ?_⟩
  · intro x
    by_cases h : x ∈ K
    · exact ((hf x h).clm B).clm_apply (hg x h)
    · exact (CAt.const 0).congr (away B i ho h).1
  · intro x
    by_cases h : x ∈ K
    · rw [pd_eval i ((hf x h).clm B).diff1 (hg x h).diff1, pd_clm i B (hf x h).diff1]
    · obtain ⟨e, p, q⟩ := away B i ho h
      rw [pd_congr _ e, pd_const, p, q, add_zero]

end

-- end internal

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] (B : F →L[ℝ] G →L[ℝ] H)

theorem by_parts (i : ι) (hc : IsCompact K) (ho : tsupport f ∩ tsupport g ⊆ K)
    (hf : COn 1 f K) (hg : COn 1 g K) :
    (∫ x, B (f x) (pd i g x) ∂μ) = -∫ x, B (pd i f x) (g x) ∂μ := /-impl-/ by
  obtain ⟨_, cp, ca, e⟩ := current B i ho hc hf hg
  rw [← integral_neg, ← integral_add_pd cp ca i (fun x => -B (pd i f x) (g x))]
  simp_rw [e, neg_add_cancel_left]

theorem by_parts_on (i : ι) (hc : IsCompact K) (ho : tsupport f ∩ tsupport g ⊆ K)
    (hf : COn 1 f K) (hg : COn 1 g K) {s : Set E} (hs : K ⊆ s) :
    (∫ x in s, B (f x) (pd i g x) ∂μ) = -∫ x in s, B (pd i f x) (g x) ∂μ := /-impl-/ by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero, by_parts μ B i hc ho hf hg]
  · exact fun _ hx => (away B i ho (mt (@hs _) hx)).2.1
  · exact fun _ hx => (away B i ho (mt (@hs _) hx)).2.2

/-- Move derivatives across pairings, without checking integrability
of the remaining terms. -/
theorem by_parts_sum [Fintype ι] (h : E → H)
    {f : ι → E → F} {g : ι → E → G} {K : ι → Set E}
    (hc : ∀ i, IsCompact (K i)) (ho : ∀ i, tsupport (f i) ∩ tsupport (g i) ⊆ K i)
    (hf : ∀ i, COn 1 (f i) (K i)) (hg : ∀ i, COn 1 (g i) (K i)) :
    (∫ x, h x + ∑ i, B (f i x) (pd i (g i) x) ∂μ) =
      ∫ x, h x - ∑ i, B (pd i (f i) x) (g i x) ∂μ := /-impl-/ by
  choose a cp ca e using fun i => current B i (ho i) (hc i) (hf i) (hg i)
  symm
  rw [← integral_add_sum_pd cp ca]
  simp_rw [e, Finset.sum_add_distrib, ← add_assoc, sub_add_cancel]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
