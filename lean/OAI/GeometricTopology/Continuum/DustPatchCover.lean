module

public import OAI.GeometricTopology.Continuum.BoundaryBumping
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.LocallyFinite

/-!
# Covering planar dust by disjoint open sets

Given a neighborhood of each point of a closed dust set, `Dust.patch` constructs
a locally finite open cover with pairwise disjoint compact closures. Each closure
fits within one of the given neighborhoods.
-/

public section

namespace OAI.GeometricTopology.Continuum

open Set _root_.Topology

lemma Dust.patch {s : Set ℂ} (hd : Dust s) (hc : IsClosed s)
    {f : ℂ → Set ℂ} (hf : ∀ x ∈ s, f x ∈ 𝓝 x) :
    ∃ P : Set (Set ℂ), s ⊆ ⋃₀ P ∧ P.PairwiseDisjoint closure ∧
      LocallyFinite (fun t : P => (t : Set ℂ)) ∧
      ∀ t ∈ P, IsOpen t ∧ IsCompact (closure t) ∧ ∃ x ∈ s, closure t ⊆ f x := by
  classical
  rcases s.eq_empty_or_nonempty with rfl|hne
  · exact ⟨∅, empty_subset _, pairwise_empty _, locallyFinite_of_finite _, fun _ h => h.elim⟩
  -- Countable cover by small open sets closed relative to s.
  have small (x : s) : ∃ V, IsOpen V ∧ (x : ℂ) ∈ V ∧ IsCompact (closure V) ∧
      closure V ⊆ f x ∧ closure V ∩ s ⊆ V := by
    obtain ⟨K, hK, hxK, hKf⟩ := exists_compact_subset isOpen_interior
      (mem_interior_iff_mem_nhds.mpr (hf _ x.2))
    obtain ⟨V, hV, hxV, hVK, hdis⟩ := (hd.mono inter_subset_right).exists_open_frontier
      (hK.inter_right hc) isClosed_singleton isOpen_interior (singleton_subset_iff.mpr hxK)
    have hsub := hVK.trans interior_subset
    refine ⟨V, hV, hxV rfl, hK.of_isClosed_subset isClosed_closure hsub,
      (hsub.trans hKf).trans interior_subset, ?_⟩
    rw [hV.frontier_eq] at hdis
    exact fun _ h => by_contra fun hn =>
      disjoint_left.mp hdis ⟨h.1, hn⟩ ⟨hsub h.1, h.2⟩
  choose V ho hx hk hsub hcl using small
  have := hne.to_subtype
  obtain ⟨g, hcov⟩ := hc.isLindelof.indexed_countable_subcover V ho
    (fun x h => mem_iUnion.mpr ⟨⟨x, h⟩, hx ⟨x, h⟩⟩)
  -- Disjointify.
  let U n := V (g n) \ ⋃ m ∈ Iio n, closure (V (g m))
  have hu n : IsOpen (U n) := (ho _).sdiff
    ((finite_Iio _).isClosed_biUnion fun _ _ => isClosed_closure)
  have uniq {x i j} (hi : x ∈ U i) (hj : x ∈ U j) : i = j := by
    rcases lt_trichotomy i j with h|h|h
    · exact (hj.2 (mem_iUnion₂_of_mem (show i ∈ Iio j from h) (subset_closure hi.1))).elim
    · exact h
    · exact (hi.2 (mem_iUnion₂_of_mem (show j ∈ Iio i from h) (subset_closure hj.1))).elim
  have hsu : s ⊆ ⋃ n, U n := by
    intro x h
    have hex := mem_iUnion.mp (hcov h)
    refine mem_iUnion.mpr ⟨_, Nat.find_spec hex, fun hbad => ?_⟩
    obtain ⟨m, hm, hm'⟩ := mem_iUnion₂.mp hbad
    exact Nat.find_min hex hm (hcl _ ⟨hm', h⟩)
  -- Restrict to a neighborhood for local finiteness.
  obtain ⟨W, hw, hsw, hwu⟩ := normal_exists_closure_subset hc (isOpen_iUnion hu) hsu
  let P n := W ∩ U n
  have disc x : ∃ t, IsOpen t ∧ x ∈ t ∧ {n | (P n ∩ t).Nonempty}.Subsingleton := by
    by_cases h : x ∈ closure W
    · obtain ⟨n, hn⟩ := mem_iUnion.mp (hwu h)
      refine ⟨U n, hu n, hn, ?_⟩
      rintro i ⟨_, ⟨-, hi⟩, hi'⟩ j ⟨_, ⟨-, hj⟩, hj'⟩
      exact (uniq hi hi').trans (uniq hj' hj)
    · refine ⟨_, isClosed_closure.isOpen_compl, h, ?_⟩
      rintro i ⟨_, ⟨hw', -⟩, hno⟩
      exact (hno (subset_closure hw')).elim
  refine ⟨range P, ?_, ?_, LocallyFinite.on_range ?_, ?_⟩
  · intro x h
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hsu h)
    exact ⟨_, mem_range_self n, hsw h, hn⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    apply disjoint_left.mpr
    intro x hi hj
    obtain ⟨t, ht, hxt, h⟩ := disc x
    obtain ⟨_, ha, hai⟩ := mem_closure_iff.mp hi t ht hxt
    obtain ⟨_, hb, hbj⟩ := mem_closure_iff.mp hj t ht hxt
    exact hne (congrArg P (h ⟨_, hai, ha⟩ ⟨_, hbj, hb⟩))
  · intro x
    obtain ⟨t, ht, hxt, h⟩ := disc x
    exact ⟨t, ht.mem_nhds hxt, h.finite⟩
  · rintro _ ⟨i, rfl⟩
    have h : closure (P i) ⊆ closure (V (g i)) :=
      closure_mono (inter_subset_right.trans sdiff_subset)
    exact ⟨hw.inter (hu i), (hk _).of_isClosed_subset isClosed_closure h,
      g i, (g i).2, h.trans (hsub _)⟩

end OAI.GeometricTopology.Continuum
