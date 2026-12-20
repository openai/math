module
public import OAI.NumberTheory.BSD.RADCOM.C13.MixedProduct
import OAI.NumberTheory.BSD.RADCOM.Pencil.BoxDom

/-!
# Domains covered by mixed cones
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Conservation

open Pen HMat
variable {T : Tower} {C : Sheet}

structure Spare (F : Pen T C) (m u : Finset ℕ) : Prop where
  supp : F.supp = m ∪ u
  disjoint : Disjoint m u
  cover {x} : x ∈ F.dom → ∃ t : HMat ℕ, t.Width m ∧ x ∈ mixedDom m u t ∧ mixedDom m u t ⊆ F.dom

namespace Spare
variable {F G H : Pen T C} {m n u v : Finset ℕ} {x y : HMat ℕ}

theorem empty (d : Domain F.supp F.dom) : Spare F F.supp ∅ where
  supp := by simp
  disjoint := by simp
  cover hx := by
    obtain ⟨q,hq,ht⟩ := d.lower hx
    refine ⟨_, d.width ht, mixedDom.mem_empty_right.mpr ⟨d.width hx,?_⟩, ?_⟩
    · rw [sub_sub_cancel]; exact (posDefOn_diagId _).rat_smul hq
    intro _ hy
    obtain ⟨w,p⟩ := mixedDom.mem_empty_right.mp hy
    exact d.upper ht w (sub_nonneg.mp (p.nonneg (w.on.sub (d.width ht).on)))


theorem full (hs : F.supp = u) (hd : F.dom = mixedDom ∅ u 0) :
    Spare F ∅ u where
  supp := by simpa
  disjoint := by simp
  cover hx := ⟨0, .zero, hd ▸ hx, hd.ge⟩

theorem product [C.Tensor] (a : Spare F m u) (b : Spare G n v) (p : H.Product F G) :
    Spare H (m ∪ n) (u ∪ v) := by
  have hd := p.disjoint
  rw [a.supp,b.supp] at hd
  refine ⟨by rw [p.supp,a.supp,b.supp,Finset.union_union_union_comm], ?_, ?_⟩
  · simp only [Finset.disjoint_union_left, Finset.disjoint_union_right] at hd ⊢
    exact ⟨⟨a.disjoint, hd.1.2.symm⟩, hd.2.1, b.disjoint⟩
  rw [p.dom, a.supp, b.supp]
  rintro x ⟨wx,_,⟨_,hx,_,hy,rfl⟩,le⟩
  obtain ⟨t,wt,hx,ha⟩ := a.cover hx
  obtain ⟨s,ws,hy,hb⟩ := b.cover hy
  refine ⟨t+s, Pen.add_width_union wt ws, ?_⟩
  rw [← mixedDom.product hd a.disjoint b.disjoint
    (wt.mono Finset.subset_union_left) (ws.mono Finset.subset_union_left)]
  exact ⟨⟨wx,_,mem_boxDom hx hy,le⟩, hull_mono _ (boxDom_mono ha hb)⟩

theorem twist (a : Spare F m u) (hx : x ∈ F.dom) (hy : y.Width u) :
    x + y ∈ F.dom := by
  obtain ⟨_,_,h,hsub⟩ := a.cover hx
  exact hsub (mixedDom.add_free h a.disjoint hy)


theorem mask (a : Spare F m u) (hx : x ∈ F.dom) : x.onSet m ∈ F.dom := by
  obtain ⟨_,_,h,hsub⟩ := a.cover hx
  exact hsub (mixedDom.onSet_markers h u)

end Spare
end OAI.NumberTheory.BSD.RADCOM.C13.Conservation
