module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Compactness.Lindelof

/-!
# Patching local estimates
-/

@[expose] public section

noncomputable section

namespace OAI.MeasureTheory.Langlands.MeasurePatch

open _root_.MeasureTheory Set Filter
open scoped Topology

variable {X Y : Type*} [MeasurableSpace X]

variable (r : Set X → Set X → Prop)
  (trans : ∀ ⦃a b c⦄, MeasurableSet a → MeasurableSet b → MeasurableSet c →
    a ⊆ b → b ⊆ c → r a b → r b c → r a c)

def Good (S : Set X) : Prop :=
  ∀ ⦃a b⦄, MeasurableSet a → MeasurableSet b → a ⊆ b → (b \ a ⊆ S) → r a b

variable (refl : ∀ a, MeasurableSet a → r a a)

include refl trans

lemma good_finite {ι : Type*} (S : ι → Set X) (m : ∀ i, MeasurableSet (S i))
    (h : ∀ i, Good r (S i)) (t : Finset ι) : Good r (⋃ i ∈ t, S i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro a b ma _ hab hba
    simp only [Finset.notMem_empty, iUnion_false, iUnion_empty, subset_empty_iff] at hba
    obtain rfl := hab.antisymm (sdiff_eq_empty.mp hba)
    exact refl a ma
  | insert i t hi ih =>
    rw [Finset.set_biUnion_insert]
    intro a c ma mc hac sub
    let b := a ∪ c ∩ S i
    have mb : MeasurableSet b := ma.union (mc.inter (m i))
    have ab : a ⊆ b := subset_union_left
    have bc : b ⊆ c := union_subset hac inter_subset_left
    refine trans ma mb mc ab bc (h i ma mb ab ?_) (ih mb mc bc ?_)
    · unfold b; exact fun _ x => (x.1.resolve_left x.2).2
    · intro x hx
      exact (sub ⟨hx.1, mt (@ab x) hx.2⟩).resolve_left (fun he => hx.2 (.inr ⟨hx.1, he⟩))

lemma chain_compact [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]
    (loc : ∀ x : X, ∃ s ∈ 𝓝 x, Good r s) :
    r ∅ univ := by
  choose s nh g using loc
  obtain ⟨t, _, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x => interior (s x))
    (fun x _ => interior_mem_nhds.mpr (nh x))
  refine good_finite r trans refl _ (fun _ => isOpen_interior.measurableSet)
    ?_ t MeasurableSet.empty MeasurableSet.univ (empty_subset _) (Subset.trans ?_ ht)
  · intro x _ _ ma mb h ht
    exact g x ma mb h (Subset.trans ht interior_subset)
  · exact subset_univ _

omit refl trans

/-- A nonnegative superadditive set function dominates the integral if
true on all sufficiently localized measurable sets. Localization may
use any measurable map to a second-countable space, e.g. the vector of
a finite number of observables. -/
lemma integral_le_of_local [TopologicalSpace Y] [HereditarilyLindelofSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (c : Set X → ℝ) (nonneg : ∀ a, MeasurableSet a → 0 ≤ c a)
    (add : ∀ ⦃a b⦄, MeasurableSet a → MeasurableSet b → a ⊆ b → c a + c (b \ a) ≤ c b)
    {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ)
    {z : X → Y} (hz : Measurable z)
    (loc : ∀ x, ∃ s ∈ 𝓝 (z x), ∀ a, MeasurableSet a → a ⊆ z ⁻¹' s →
      (∫ w in a, f w ∂μ) ≤ c a) :
    ∫ w, f w ∂μ ≤ c univ := by
  choose S nh h using loc
  obtain ⟨T, hT, hcov⟩ := (HereditarilyLindelofSpace.isLindelof (range z)).elim_countable_subcover
    (fun x => interior (S x)) (fun _ => isOpen_interior)
    (by rintro _ ⟨x, rfl⟩; exact mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (nh x)⟩)
  have := hT.to_subtype
  let A (x : T) := z ⁻¹' interior (S x)
  let B (s : Finset T) := ⋃ x ∈ s, A x
  have m x : MeasurableSet (A x) := isOpen_interior.measurableSet.preimage hz
  have m' s : MeasurableSet (B s) := s.measurableSet_biUnion fun x _ => m x
  have mono : Monotone B := fun _ _ hs => biUnion_subset_biUnion_left (Finset.coe_subset.mpr hs)
  have cov : ⋃ s, B s = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi, hix⟩ := mem_iUnion₂.mp (hcov (mem_range_self x))
    let j : T := ⟨i, hi⟩
    exact mem_iUnion.mpr ⟨{j}, mem_iUnion₂.mpr ⟨j, Finset.mem_singleton_self _, hix⟩⟩
  have lim := tendsto_setIntegral_of_monotone m' mono hf.integrableOn
  rw [cov, setIntegral_univ] at lim
  refine le_of_tendsto' lim fun s => ?_
  let g a := (∫ w in a, f w ∂μ) - c a
  have hA x : Good (fun a b => g b ≤ g a) (A x) := by
    intro a b ma mb hab hs
    have e := h x (b \ a) (mb.diff ma) (Subset.trans hs
      (preimage_mono interior_subset))
    rw [setIntegral_sdiff ma hf.integrableOn hab] at e
    dsimp [g]
    linarith [add ma mb hab]
  have le : g (B s) ≤ g ∅ :=
    good_finite (fun a b => g b ≤ g a) (fun _ _ _ _ _ _ _ _ hab hbc => hbc.trans hab)
      (fun _ _ => le_rfl)
      A m hA s MeasurableSet.empty (m' s) (empty_subset _) sdiff_subset
  have he := nonneg ∅ MeasurableSet.empty
  unfold g at le
  rw [setIntegral_empty] at le
  exact (show _ ≤ c (B s) by linarith).trans ((le_add_of_nonneg_right
    (nonneg _ (MeasurableSet.univ.diff (m' s)))).trans
      (add (m' s) MeasurableSet.univ (subset_univ _)))

end OAI.MeasureTheory.Langlands.MeasurePatch
