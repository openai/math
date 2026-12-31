module

public import OAI.NumberTheory.Langlands.AG.ChowPoint
public import OAI.NumberTheory.Langlands.AG.Op.Wind
public import OAI.NumberTheory.Langlands.AG.CycleAPI
public import OAI.NumberTheory.Langlands.AG.DimensionRelative
import OAI.NumberTheory.Langlands.AG.ChowCut
import Mathlib.Data.Int.LeastGreatest

/-!
# Dimension via strong covers
-/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space Cy

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [CycleAPI k]
  {X : Space k} [Good X] {d : ℤ}

lemma Duality.iDim_le {a : CH X} (h : Duality a d) (x : X.Pt) : iDim x ≤ d := by
  have hd := CycleAPI.dim_finite X
  obtain ⟨n,hn⟩ := exists_dim_le_nat hd
  obtain ⟨_,⟨y,rfl⟩,hy⟩ := Int.exists_greatest_of_bdd
    (P := fun j => ∃ y : X.Pt, iDim y = j)
    ⟨n, by rintro _ ⟨y,rfl⟩; exact (dim_le_nat hd n).mp hn (Set.mem_univ y)⟩
    ⟨_,x,rfl⟩
  have hm (z : X.Pt) : iDim z ≤ iDim y := hy _ ⟨z,rfl⟩
  obtain ⟨v,hv,rfl⟩ := classMap_surj h.degree
  have hg : gen y ∈ graded X (iDim y) := gen_mem_graded.mpr rfl
  have hc := classMap_grade hg
  have hx := cut_graded (h.fromClass_degree (𝟙 X) hc) hv
  rw [sub_sub_cancel] at hx
  have eq := classMap_inj (fun z _ => hm z) hx hg
    ((classMap_cut ..).trans (h.fromClass_eval ..))
  have mem : y ∈ carrier v := by
    suffices ptMap (𝟙 X) y ∈ carrier v by simpa
    exact carrier_cut _ v (by rw [eq, carrier_gen]; exact subset_closure rfl)
  exact (hm x).trans (carrier_dimLE hd hv mem)

private lemma dimLE_aux (h : ∀ x : X.Pt, iDim x ≤ d) : DimLE X d := by
  refine dim_le_iff.mpr fun x => ?_
  have hs : (dimCl x : WithBot ℕ∞) = dimBound (iDim x) := by
    simp [iDim, ← WithBot.coe_natCast, ENat.natCast_toNat
      (dimCl_ne_top_of_dim (CycleAPI.dim_finite X) x)]
  exact hs.trans_le (dimBound_mono (h x))

lemma Duality.size_bound {a : CH X} (h : Duality a d) : DimLE X d :=
  dimLE_aux h.iDim_le

variable [Good (pt k)] [ChowPointAPI k]

lemma Op.Wind.dimLE (h : Wind X.toPt d) : DimLE X d := by
  refine dimLE_aux fun x => ?_
  obtain ⟨W,u,α,h,y,rfl⟩ := h x
  have := h.rep.source
  have b := (pt_duality k).strong h
  rw [zero_sub, neg_neg] at b
  exact (CycleAPI.ptMap_le u y).trans (b.iDim_le y)

end OAI.NumberTheory.Langlands.AG
