module

public import OAI.NumberTheory.Langlands.DG.DGShrink

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Diag

variable {D : DGCat} [Stable D] {K L : Shape} {I : Type}

theorem factor_points (f : Diag K D) (g : Diag L D) (X : I → D.Obj) :
    ∃ (C : DGCat.{0}) (_ : Stable C) (J : Strict C D) (f' : Diag K C) (g' : Diag L C),
      J.QFF ∧ (J.post K).obj f' = f ∧ (J.post L).obj g' = g ∧ ∀ i, ∃ x, J.obj x = X i := by
  obtain ⟨_,Y,h,k⟩ := D.exists_small (Sum.elim X (Sum.elim f.ob g.ob))
  obtain ⟨f',e⟩ := factor_reindex Y f (fun i => k (.inr (.inl i)))
  obtain ⟨g',d⟩ := factor_reindex Y g (fun i => k (.inr (.inr i)))
  exact ⟨_,h,D.reindexι Y,f',g',D.reindex_qff Y,e,d, fun i => k (.inl i)⟩

theorem factor_point (f : Diag K D) (g : Diag L D) (X : D.Obj) :
    ∃ (C : DGCat.{0}) (_ : Stable C) (J : Strict C D)
      (f' : Diag K C) (g' : Diag L C) (x : C.Obj),
      J.QFF ∧ (J.post K).obj f' = f ∧ (J.post L).obj g' = g ∧ J.obj x = X := by
  obtain ⟨C,h,J,f',g',q,e,d,w⟩ := factor_points f g (fun _ : Unit => X)
  obtain ⟨x,hx⟩ := w ()
  exact ⟨C,h,J,f',g',x,q,e,d,hx⟩

end Diag

theorem DGCat.factor_point (D : DGCat) [Stable D] (X : D.Obj) :
    ∃ (C : DGCat.{0}) (_ : Stable C) (J : Strict C D) (x : C.Obj), J.QFF ∧ J.obj x = X := by
  obtain ⟨_,Y,h,k⟩ := D.exists_small (fun _ : Unit => X)
  obtain ⟨x,e⟩ := k ()
  exact ⟨_,h,D.reindexι Y,x,D.reindex_qff Y,e⟩

end OAI.NumberTheory.Langlands.DG
