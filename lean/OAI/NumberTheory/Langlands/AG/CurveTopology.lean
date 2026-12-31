module

public import OAI.NumberTheory.Langlands.AG.DimensionBasic
public import Mathlib.Topology.NoetherianSpace

/-! # Finiteness criterion for closed sets on curves -/

public section

namespace OAI.NumberTheory.Langlands.AG

open TopologicalSpace

variable {k : Type} [CommRing k] {X : Space k} {s : Set X.Pt}

lemma pt_isMax_dim_one (h : dim X ≤ 1) {x : X.Pt} (hx : ¬ IsMin x) : IsMax x := by
  obtain ⟨y,hy⟩ := not_isMin_iff.mp hx
  have e : dimCl y ≤ 1 := WithBot.coe_le_coe.mp ((dimCl_le_dim y).trans h)
  have t := (dimCl_add_one_le hy).trans e
  rw [← dimCl_eq_zero]
  exact le_antisymm ((ENat.add_le_add_iff_right (k := 1) (by simp)).mp
    (by simpa only [zero_add] using t)) bot_le

variable [T0Space X.Pt] [QuasiSober X.Pt] [NoetherianSpace X.Pt]

lemma finite_of_isMax (hs : IsClosed s) (h : ∀ x ∈ s, IsMax x) : s.Finite := by
  obtain ⟨c,hc,cl,ir,rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hs
  refine hc.sUnion fun t ht => ?_
  obtain ⟨x,rfl⟩ := QuasiSober.sober (ir t ht) (cl t ht)
  have hx := h x ⟨_,ht,subset_closure rfl⟩
  rw [(isMax_iff_closed.mp hx).closure_eq]
  exact Set.finite_singleton _

lemma finite_of_curve [IrreducibleSpace X.Pt] (hd : dim X ≤ 1)
    (hs : IsClosed s) (hn : s ≠ Set.univ) : s.Finite := by
  refine finite_of_isMax hs fun x hx => pt_isMax_dim_one hd (fun e => hn ?_)
  rw [pt_isMin_iff, irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at e
  exact Set.eq_univ_of_univ_subset (e ▸ closure_minimal (Set.singleton_subset_iff.mpr hx) hs)

end OAI.NumberTheory.Langlands.AG
