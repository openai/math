module

public import OAI.NumberTheory.Langlands.AG.RatFin

namespace OAI.NumberTheory.Langlands.AG
open Set
public lemma spread_irred {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : Topology.IsInducing f) (hi : IsIrreducible (Set.range f)) :
    IrreducibleSpace X := by
  rw [irreducibleSpace_def,Set.top_eq_univ]
  obtain ⟨_,x,-⟩ := hi.nonempty
  refine ⟨⟨x,trivial⟩,?_⟩
  rintro U V hU hV ⟨x,-,hx⟩ ⟨y,-,hy⟩
  obtain ⟨u,hu,rfl⟩ := hf.isOpen_iff.mp hU
  obtain ⟨v,hv,rfl⟩ := hf.isOpen_iff.mp hV
  obtain ⟨_,⟨z,rfl⟩,hz⟩ := hi.2 u v hu hv ⟨_,mem_range_self _,hx⟩ ⟨_,mem_range_self _,hy⟩
  exact ⟨z,trivial,hz⟩

end OAI.NumberTheory.Langlands.AG
