module
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Grid
public import OAI.NumberTheory.BSD.RADCOM.Cat.Sub
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt

/-!
# Grid reindexings

Groupoid of reindexings; transport product compatibility along
reindexings of either source or factors.
-/

namespace OAI.NumberTheory.BSD.RADCOM.C11.Grid
open Sheet Sheet.Arr C11EC

attribute [local wt_fwd] Reindex.on Reindex.iso IsProd.on IsProd.iso

attribute [local wt] Ob.Hom.src_arr Ob.Hom.tgt_arr

public section

variable {C : Sheet} [C.Linear KB]
variable {X Y Z : C.Ob} {I Λ J M K N : Type}
variable {g : Grid X I Λ} {h : Grid Y J M} {k : Grid Z K N}

namespace Reindex

variable (g) in
theorem refl : g.Reindex g (.refl _) (.refl _) X.id where
  on := by wt
  iso := by wt
  σ _ := by rwₒ [comp_id,id_comp]; rfl
  B _ := by rwₒ [comp_id,id_comp]; rfl

variable {e : J ≃ I} {b : Λ ≃ M} {d : K ≃ J} {c : M ≃ N}
variable {f l : C.Arr}

theorem trans (p : g.Reindex h e b f) (q : h.Reindex k d c l) :
    g.Reindex k (d.trans e) (b.trans c) (f ⊚ l) where
  on := by wt
  iso := by wt
  σ a := by rw [← comp_assoc, p.σ, comp_assoc, q.σ]; rfl
  B u := by
    let v : GridBase J M → KB := fun w => u (c w.1, fun i => w.2 (d i))
    change (g.B (fun w => v (b w.1, fun i => w.2 (e i)))).arr ⊚ _ = _
    rw [← comp_assoc, p.B, comp_assoc]
    rw [comp_assoc f l, ← q.B]

theorem σ' (p : g.Reindex h e b f) (a) :
    f ⊚ (h.σ a).arr = (g.σ (fun i => a (e.symm i))).arr ⊚ f := by
  rw [p.σ]
  simp

theorem B' (p : g.Reindex h e b f) (u) :
    f ⊚ (h.B (fun w => u (b.symm w.1, fun i => w.2 (e.symm i)))).arr =
    (g.B u).arr ⊚ f := by
  rw [← p.B]
  simp

theorem symm (p : g.Reindex h e b f) :
    h.Reindex g e.symm b.symm f.inv where
  on := by wt
  iso := by wt
  σ a := by
    apply p.iso.mono.cancel (by wt) (by wt)
    rwₒ [← comp_assoc, p.σ', comp_assoc, p.iso.comp_inv, comp_id,
         ← comp_assoc, p.iso.comp_inv, id_comp]
  B u := by
    apply p.iso.mono.cancel (by wt) (by wt)
    rwₒ [← comp_assoc, p.B', comp_assoc, p.iso.comp_inv, comp_id,
         ← comp_assoc, p.iso.comp_inv, id_comp]

theorem eq_of_id {g' : Grid X I Λ} (p : g.Reindex g' (.refl _) (.refl _) X.id) :
    g = g' := by
  refine Grid.ext (fun u => Ob.Hom.ext ?_) (fun a => Ob.Hom.ext ?_)
  · have h := p.B u
    rwₒ [comp_id,id_comp] at h
    exact h
  · have h := p.σ a
    rwₒ [comp_id,id_comp] at h
    exact h

end Reindex

variable [C.Tensor]
variable {X' Y' Z' : C.Ob} {I' Λ' J' M' K' N' : Type}
variable {g' : Grid X' I' Λ'} {h' : Grid Y' J' M'} {k' : Grid Z' K' N'}
variable {e : J ⊕ K ≃ I} {b : Λ ≃ M × N} {f : C.Arr}

theorem Reindex.isProd {d : I ≃ I'} {c : Λ' ≃ Λ} {l : C.Arr}
    (p : g'.Reindex g d c l) (q : g.IsProd h k e b f) :
    g'.IsProd h k (e.trans d) (c.trans b) (l ⊚ f) where
  on := by wt
  iso := by wt
  σ a := by rw [← comp_assoc, p.σ, comp_assoc, q.σ]; rfl
  B u v := by
    let t : GridBase I Λ → KB := fun w =>
      u ((b w.1).1, fun i => w.2 (e (.inl i))) *
      v ((b w.1).2, fun i => w.2 (e (.inr i)))
    change (g'.B (fun w => t (c w.1, fun i => w.2 (d i)))).arr ⊚ _ = _
    rw [← comp_assoc, p.B, comp_assoc, comp_assoc l f, ← q.B]

theorem IsProd.reindex {d : J' ≃ J} {c : M ≃ M'} {d₂ : K' ≃ K} {c₂ : N ≃ N'} {l l₂ : C.Arr}
    (p : g.IsProd h k e b f) (q : h.Reindex h' d c l) (r : k.Reindex k' d₂ c₂ l₂) :
    g.IsProd h' k' ((d.sumCongr d₂).trans e) (b.trans (c.prodCongr c₂)) (f ⊚ l * l₂) where
  on := by wt
  iso := by wt
  σ a := by
    rwₒ [← comp_assoc, p.σ, comp_assoc, ← comp_mul_comp, q.σ, r.σ, comp_mul_comp]
    rfl
  B u v := by
    rwₒ [comp_assoc f, ← comp_mul_comp, ← q.B, ← r.B, comp_mul_comp, ← comp_assoc f, ← p.B]
    rfl

end
end OAI.NumberTheory.BSD.RADCOM.C11.Grid
