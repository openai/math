module
import OAI.NumberTheory.Langlands.AG.Fibers
import OAI.NumberTheory.Langlands.AG.Locally
import OAI.NumberTheory.Langlands.AG.Spectral
import OAI.NumberTheory.Langlands.AG.T0

public import OAI.NumberTheory.Langlands.AG.Formula
import OAI.NumberTheory.Langlands.AG.Trdeg

public section
namespace OAI.NumberTheory.Langlands.AG
open Space Topology Order _root_.CategoryTheory

variable {k : Type} [Field k] {X : Space k}

private lemma degree_subspace {S : Set X.Pt} [QuasiSober S] [T0Space X.Pt] :
    topologicalKrullDim S = krullDim S := by
  rw [← krullDim_orderDual (α := S)]
  refine krullDim_eq_of_orderIso (@OrderIso.trans _ _ _ _ (specializationOrder S).toLE _ irreducibleSetEquivPoints ?_)
  exact ⟨Equiv.refl _, IsInducing.subtypeVal.specializes_iff⟩

lemma LocallyFiniteExpansion.topologicalKrullDim_eq
    (h : LocallyFiniteExpansion (toPt X)) {S : Set X.Pt} (hs : IsLocallyClosed S) :
    topologicalKrullDim S = dimSet S := by
  obtain ⟨U,V,o,c,e⟩ := hs
  have := h.scheme
  have : QuasiSober X.Pt := pt_quasiSober _
  have := o.isOpenEmbedding_subtypeVal.quasiSober
  have : QuasiSober S := e ▸ QuasiSober.inter_of_isClosed_of_quasiSober_left U c
  have a := openImm_onSet o
  let Y : Space k := (X.onSet U).space
  let j : Y ⟶ X := (X.onSet U).ι
  have hy : LocallyFiniteExpansion (toPt Y) := (a.locally _).comp h
  have m (x : S) : (x:X.Pt) ∈ U ∩ V := by rw [← e]; exact x.property
  have ex (x : S) : (x:X.Pt) ∈ Set.range (ptMap j) := by
    unfold j; rw [range_ptMap_onSet]; exact (m x).1
  choose f eq using ex
  have dt (x : S) : coheight x = dimCl (x:X.Pt) := by
    rw [← eq,hy.dimCl_mono h]
    refine coheight_eq_of_strictMono f (fun u v d =>
      (pt_lt_iff a.pt.isInducing).mp (by change ptMap j _ < ptMap j _; rwa [eq,eq])) ?_ _
    intro t y d
    have r := (pt_lt_iff a.pt.isInducing).mpr d
    change ptMap j _ < ptMap j _ at r
    rw [eq] at r
    have mt : ptMap j y ∈ S := by
      rw [e]
      exact ⟨(range_ptMap_onSet U).le ⟨y,rfl⟩,
        Specializes.mem_closed r.le c (m t).2⟩
    exact ⟨⟨_,mt⟩,r,a.pt.injective (eq _)⟩
  rw [degree_subspace,krullDim_eq_iSup_coheight]
  simp only [dt,iSup_subtype,dimSet]

end OAI.NumberTheory.Langlands.AG
