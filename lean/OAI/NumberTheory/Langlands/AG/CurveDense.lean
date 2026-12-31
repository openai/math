module

public import OAI.NumberTheory.Langlands.AG.MorphismsAPI
public import OAI.NumberTheory.Langlands.AG.NoetherianDefs
public import OAI.NumberTheory.Langlands.AG.DimensionRelative

import OAI.NumberTheory.Langlands.AG.CurveTopology
import OAI.NumberTheory.Langlands.AG.DimensionExtension
import OAI.NumberTheory.Langlands.AG.Fibers
import OAI.NumberTheory.Langlands.AG.T0
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Spectral
import OAI.NumberTheory.Langlands.AG.Noetherian
import OAI.NumberTheory.Langlands.AG.FiniteType

/-! # A curve with a dense open étale over a curve -/

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space TopologicalSpace

variable {k : Type} [CommRing k] {X Y U : Space k}

attribute [local instance] pt_quasiSober

public lemma generic_mem_dense [NoetherianScheme X] {s : Set X.Pt}
    (hs : IsOpen s) (hd : Dense s) {x : X.Pt} (hx : IsMin x) : x ∈ s := by
  obtain ⟨_,ho,hne,hsub⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent _
    (pt_isMin_iff.mp hx)
  obtain ⟨y,hyo,hy⟩ := hd.inter_open_nonempty _ ho hne
  exact (specializes_iff_mem_closure.mpr (hsub hyo)).mem_open hs hy

variable {K : Type} [Field K] [Algebra k K]
  {f : X ⟶ Y} {g : Y ⟶ Spec (CommAlgCat.of k K)}

public lemma dense_curve [ProperFiniteAPI k] (hf : Proper f) (hg : FiniteType g)
    (hp : FibersPureDim g 1) {i : U ⟶ X} (hi : OpenImm i)
    (hd : DenseRange (ptMap i)) (he : Etale (i ≫ f)) :
    FibersPureDim (f ≫ g) 1 ∧ FiniteMap f := by
  have := hg.noetherian
  have := hf.finiteType.noetherian
  have ly := hg.locallyFiniteType.locallyFiniteExpansion
  have lx := (hf.finiteType.comp hg).locallyFiniteType.locallyFiniteExpansion
  have hu : PureDim U 1 := hp.etale ly he (Field.toIsField K) .of_id_fst
  have hx : PureDim X 1 := by
    intro x h
    obtain ⟨u,rfl⟩ := generic_mem_dense hi.pt.isOpen_range hd h
    exact (hi.etale.fibersPureDim.dimCl_spec hi.etale.locallyFiniteExpansion lx
      (Field.toIsField K) u).trans (hu _ ((isMin_of_openEmbedding hi.pt _).mp h))
  refine ⟨(fibersPureDim_spec_iff lx (Field.toIsField K) _).mpr hx, ?_⟩
  apply hf.finite_of_specializes
  intro y
  obtain ⟨z,hz,hc⟩ := isClosed_closure.exists_closed_singleton (Set.singleton_nonempty y).closure
  refine ⟨z, specializes_iff_mem_closure.mpr hz, finite_of_isMax (hc.preimage (continuous_ptMap _)) ?_⟩
  rintro x (e : ptMap f x = z)
  apply pt_isMax_dim_one (by simpa using hx.dim_le)
  intro h
  obtain ⟨u,rfl⟩ := generic_mem_dense hi.pt.isOpen_range hd h
  have w := he.fibersPureDim.dimCl_spec he.locallyFiniteExpansion ly (Field.toIsField K) u
  rw [ptMap_comp,e,dimCl_eq_zero.mpr (isMax_iff_closed.mpr hc),
      hu _ ((isMin_of_openEmbedding hi.pt _).mp h)] at w
  simp at w

end OAI.NumberTheory.Langlands.AG
