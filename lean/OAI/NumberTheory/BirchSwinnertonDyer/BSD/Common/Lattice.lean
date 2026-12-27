module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Flow
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Components
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Period lattices and components
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Topology

namespace BSD.Common.Arch

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]

lemma span_ker_eq_top [FiniteDimensional ℝ E] [CompactSpace G]
    (f : E →+ G) (hf : IsOpenMap f) :
    Submodule.span ℝ (f.ker : Set E) = ⊤ := by
  by_contra h
  obtain ⟨φ, hφ, hbot⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr h) inferInstance
  have hc : IsCompact (Set.range f) :=
    (f.range.isClosed_of_isOpen hf.isOpen_range).isCompact
  let U (t : ℝ) := f '' (φ ⁻¹' Set.Iio t)
  have ho t : IsOpen (U t) :=
    hf _ (isOpen_Iio.preimage φ.continuous_of_finiteDimensional)
  have hs : Set.range f ⊆ ⋃ t, U t := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨t, ht⟩ := exists_gt (φ x)
    exact Set.mem_iUnion.mpr ⟨t, x, ht, rfl⟩
  have hm : Monotone U := fun _ _ h =>
    Set.image_mono (Set.preimage_mono (Set.Iio_subset_Iio h))
  obtain ⟨t, ht⟩ := hc.elim_directed_cover U ho hs hm.directed_le
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_ne_zero hφ t
  obtain ⟨y, hy, hyx⟩ := ht (Set.mem_range_self x)
  have h0 : φ (y - x) ∈ (⊥ : Submodule ℝ ℝ) := by
    rw [← hbot]
    exact ⟨_, Submodule.subset_span (show f (y-x) = 0 by rw [map_sub, hyx, sub_self]), rfl⟩
  rw [Submodule.mem_bot, map_sub, sub_eq_zero, hx] at h0
  exact (show φ y < t from hy).ne h0

end BSD.Common.Arch

namespace BSD.Common.GS

open scoped Analytic

variable {K : Type} [RCLike K] (G : GS K) [G.IsSmooth]

theorem continuous_exp : Continuous G.exp :=
  G.isLocalHomeomorph_exp.continuous

theorem isOpenMap_exp : IsOpenMap G.exp :=
  G.isLocalHomeomorph_exp.isOpenMap

theorem isClopen_range_exp : IsClopen (Set.range G.exp) :=
  ⟨G.exp.range.isClosed_of_isOpen G.isOpenMap_exp.isOpen_range,
    G.isOpenMap_exp.isOpen_range⟩

theorem range_exp : Set.range G.exp = connectedComponent 0 :=
  Set.Subset.antisymm
    ((isPreconnected_range G.continuous_exp).subset_connectedComponent ⟨0, map_zero _⟩)
    (G.isClopen_range_exp.connectedComponent_subset ⟨0, map_zero _⟩)

instance : DiscreteTopology G.lattice := by
  let s : Set G.Lie := ↑G.lattice
  have hs : G.exp '' s = {0} :=
    Set.Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hx)
      (Set.singleton_subset_iff.mpr ⟨0, G.lattice.zero_mem, map_zero _⟩)
  have : DiscreteTopology (G.exp '' s) := by rw [hs]; infer_instance
  exact G.isLocalHomeomorph_exp.isLocalHomeomorphOn.discreteTopology_of_image


theorem numComponents_pos_of_compact [CompactSpace (G.pt (.id K))] :
    0 < G.numComponents := by
  have := G.exp.range.quotient_finite_of_isOpen G.isOpenMap_exp.isOpen_range
  exact Nat.card_pos

theorem isZLattice_of_compact [CompactSpace (G.pt (.id K))] :
    IsZLattice ℝ G.lattice :=
  ⟨Arch.span_ker_eq_top G.exp G.isOpenMap_exp⟩

instance [G.IsAV] : IsZLattice ℝ G.lattice :=
  G.isZLattice_of_compact


theorem numComponents_eq :
    G.numComponents = Nat.card (ConnectedComponents (G.pt (.id K))) := by
  apply Nat.card_congr
  refine Quotient.congrRight (fun x y => ?_)
  rw [QuotientAddGroup.leftRel_apply]
  change -x + y ∈ Set.range G.exp ↔ connectedComponent x = connectedComponent y
  rw [G.range_exp, eq_comm, connectedComponent_eq_iff_mem,
    ← Set.vadd_mem_vadd_set_iff (a := x) (s := connectedComponent 0),
    vadd_connectedComponent, add_zero, vadd_eq_add, add_neg_cancel_left]

section
variable {R : Type} [CommRing R] [Algebra R K]
  (X : GS R) [(X.bc (algebraMap R K)).IsSmooth]

theorem continuous_expOver : Continuous (X.expOver K) :=
  (X.bc (algebraMap R K)).continuous_exp

theorem isLocalHomeomorph_expOver : IsLocalHomeomorph (X.expOver K) :=
  (X.bc (algebraMap R K)).isLocalHomeomorph_exp

theorem range_expOver : Set.range (X.expOver K) = connectedComponent 0 :=
  (X.bc (algebraMap R K)).range_exp
end

end BSD.Common.GS

namespace BSD.Common.Arch

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} {L : Submodule ℤ E} [DiscreteTopology L]

theorem lattice_linearIndependent {v : ι → L} (hv : LinearIndependent ℤ v) :
    LinearIndependent ℝ (fun i => (v i : E)) := by
  have := hv.finite
  let := Fintype.ofFinite ι
  rw [linearIndependent_iff_card_eq_finrank_span,
    Real.finrank_eq_int_finrank_of_discrete, ← linearIndependent_iff_card_eq_finrank_span]
  · exact hv.map' L.subtype (by simp)
  · apply DiscreteTopology.of_subset (s := (L : Set E)) inferInstance
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (v i).property

theorem lattice_isBaseChange (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    IsBaseChange ℝ L.subtype := by
  let b := Free.chooseBasis ℤ L
  let e := (b.baseChange ℝ).equiv (b.ofZLatticeBasis ℝ L) (Equiv.refl _)
  refine IsBaseChange.of_equiv e ?_
  let u := ((e.restrictScalars ℤ).toLinearMap.comp (TensorProduct.mk ℤ ℝ L 1))
  suffices u = L.subtype from fun x => LinearMap.congr_fun this x
  refine b.ext (fun i => ?_)
  change e (TensorProduct.tmul _ _ _) = _
  simp only [e, ← Basis.baseChange_apply, Basis.equiv_apply, Equiv.refl_apply,
    Basis.ofZLatticeBasis_apply]
  rfl

end BSD.Common.Arch

end OAI.NumberTheory.BirchSwinnertonDyer
