module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Precompact strict fundamental domain for uniform lattices
-/

public section

noncomputable section

open Filter Topology MeasureTheory Set

namespace OAI.MeasureTheory.Langlands.LatticeDomain

theorem exists_precompact_section {X Y : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [CompactSpace Y]
    {q : X → Y} (qc : Continuous q) (qo : IsOpenMap q) (qs : Function.Surjective q)
    (qi : ∀ x, ∃ U ∈ 𝓝 x, InjOn q U) :
    ∃ D : Set X, MeasurableSet D ∧ IsCompact (closure D) ∧ BijOn q D univ := by
  suffices ∀ s : Set Y, IsCompact s →
      ∃ D : Set X, MeasurableSet D ∧ IsCompact (closure D) ∧ InjOn q D ∧
        IsOpen (q '' D) ∧ s ⊆ q '' D by
    obtain ⟨D, mD, cD, iD, -, hD⟩ := this _ isCompact_univ
    exact ⟨D, mD, cD, mapsTo_univ _ _, iD, hD⟩
  intro s hs
  refine hs.induction_on ?_ ?_ ?_ ?_
  · exact ⟨∅, by simp⟩
  · rintro _ _ sub ⟨D, m, c, i, o, h⟩
    exact ⟨D, m, c, i, o, sub.trans h⟩
  · rintro _ _ ⟨U, mU, cU, iU, oU, hU⟩ ⟨V, mV, cV, iV, oV, hV⟩
    let D := U ∪ (V \ q ⁻¹' (q '' U))
    have im : q '' D = q '' U ∪ q '' V := by
      simp [D, image_union, image_sdiff_preimage]
    refine ⟨D, mU.union (mV.diff (oU.preimage qc).measurableSet), ?_, ?_,
      im.symm ▸ oU.union oV, im.symm ▸ union_subset_union hU hV⟩
    · exact (cU.union cV).closure_of_subset
        (union_subset_union subset_closure (sdiff_subset.trans subset_closure))
    · rintro x (hx|hx) y (hy|hy) e
      · exact iU hx hy e
      · exact False.elim (hy.2 ⟨_, hx, e⟩)
      · exact False.elim (hx.2 ⟨_, hy, e.symm⟩)
      · exact iV hx.1 hy.1 e
  · intro y _
    obtain ⟨x, rfl⟩ := qs y
    obtain ⟨U, hx, i⟩ := qi x
    obtain ⟨K, kx, kU, kc⟩ := LocallyCompactSpace.local_compact_nhds _ _ hx
    have o := qo (interior K) isOpen_interior
    exact ⟨_, mem_nhdsWithin_of_mem_nhds (o.mem_nhds
      ⟨_, mem_interior_iff_mem_nhds.mpr kx, rfl⟩),
      interior K, isOpen_interior.measurableSet, kc.closure_of_subset interior_subset,
      i.mono (interior_subset.trans kU), o, le_rfl⟩

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (L : AddSubgroup X) [DiscreteTopology L] [CompactSpace (X ⧸ L)]

theorem exists_strict_domain :
    ∃ D : Set X, MeasurableSet D ∧ IsCompact (closure D) ∧
      ∀ x : X, ∃! a : L, a +ᵥ x ∈ D := by
  let q : X → X ⧸ L := QuotientAddGroup.mk
  have qi (x : X) : ∃ U ∈ 𝓝 x, InjOn q U := by
    obtain ⟨V, oV, eV⟩ := isOpen_induced_iff.mp (isOpen_discrete ({0} : Set L))
    have h0 : (0 : X) ∈ V := show (0 : L) ∈ _ from eV.symm ▸ mem_singleton _
    have h : Tendsto (fun p : X × X => p.1 - p.2) (𝓝 x ×ˢ 𝓝 x) (𝓝 0) := by
      simpa using (tendsto_fst (f := 𝓝 x) (g := 𝓝 x)).sub tendsto_snd
    obtain ⟨U, hU, W, hW, sub⟩ := mem_prod_iff.mp (h (oV.mem_nhds h0))
    refine ⟨_, inter_mem hU hW, fun y hy z hz e => ?_⟩
    let a : L := ⟨y - z, QuotientAddGroup.eq_iff_sub_mem.mp e⟩
    have ha : a ∈ ({0} : Set L) := by
      rw [← eV]
      exact sub (a := (y,z)) ⟨hy.1, hz.2⟩
    exact sub_eq_zero.mp (congrArg Subtype.val (mem_singleton_iff.mp ha))
  obtain ⟨D, mD, cD, bD⟩ := exists_precompact_section QuotientAddGroup.continuous_mk
    QuotientAddGroup.isOpenMap_coe (QuotientAddGroup.mk'_surjective L) qi
  refine ⟨D, mD, cD, fun x => ?_⟩
  obtain ⟨y, hy, e⟩ := bD.surjOn (mem_univ (q x))
  refine ⟨⟨y - x, QuotientAddGroup.eq_iff_sub_mem.mp e⟩, ?_, fun a ha => ?_⟩
  · change y - x + x ∈ D
    rwa [sub_add_cancel]
  · refine Subtype.ext (eq_sub_iff_add_eq.mpr (bD.injOn ha hy ?_))
    rw [e]
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    change a.val + x - x ∈ L
    rw [add_sub_cancel_right]
    exact a.property

theorem exists_domain (μ : Measure X) :
    ∃ D, IsAddFundamentalDomain L D μ ∧ MeasurableSet D ∧ IsCompact (closure D) := by
  obtain ⟨D, mD, cD, h⟩ := exists_strict_domain L
  exact ⟨D, .mk' mD.nullMeasurableSet h, mD, cD⟩

end OAI.MeasureTheory.Langlands.LatticeDomain
