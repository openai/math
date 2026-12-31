module

public import OAI.NumberTheory.Langlands.DG.Cell.FibSparse
public import OAI.NumberTheory.Langlands.DG.Cell.Flag.FibRaw

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


open CategoryTheory Diag

variable {L : Shape} {C : DGCat} {D : DGCat} {F : Strict C D}
  {r : L.Hom K}

open Function

theorem surj_move (r : L.Hom K) (F : Strict C D) (f g : Diag K C)
    (h : ∀ (n) (p : L.Co D (reassign r.raw F f.ob) (reassign r.raw F g.ob)),
      Deg n p → ∃ q, coBoth r.raw F q = p) :
    Surjective (@(r.move F).map f g) := by
  intro y
  induction y using Gr.induction with
  | add _ _ a b =>
    obtain ⟨x,rfl⟩ := a
    obtain ⟨z,rfl⟩ := b
    exact ⟨_,map_add _ x z⟩
  | pure n y d =>
    have d' := deg_co_iff.mpr d
    obtain ⟨q,e⟩ := h n _ d'
    obtain ⟨x,rfl⟩ := (co (f := f) (g := g)).surjective q
    exact ⟨x,co.injective ((r.co_move F x).trans e)⟩

theorem surj_pull (m : r.Mono) (C : DGCat) (f g : Diag K C) :
    Surjective (@(r.pull C).map f g) := by
  refine surj_move r (.id C) f g fun n p d => ?_
  obtain ⟨q,_,e⟩ := lift_over (x := f.ob) (y := g.ob) m d
  exact ⟨q,e⟩

theorem surj_post (h : F.Fib) (K : Shape) (f g : Diag K C) :
    Surjective (@(F.post K).map f g) := by
  refine surj_move (.id K) F f g fun n p d => ?_
  obtain ⟨q,_,e,_⟩ := lift_push (x := f.ob) (y := g.ob) h d
  exact ⟨q,e⟩


theorem pull_fib (m : r.Mono) (C : DGCat) : (r.pull C).Fib := by
  refine Flag.fib (surj_pull m C) ?_
  intro g A s
  have h := blank_sparse C
  obtain ⟨p⟩ := h.map C (blankDiag C)
  obtain ⟨T,t,a,_⟩ := Flag.diamond m (h.fib p) g A (Flag.refl _) s rfl ((h.diag L).flags ..)
  exact ⟨T,t.symm,a⟩

theorem post_fib (h : F.Fib) (K : Shape) : (F.post K).Fib := by
  refine Flag.fib (surj_post h K) ?_
  intro g B s
  obtain ⟨T,t,_,b⟩ := Flag.diamond (blank_mono K) h g (Flag.refl _) B rfl s
    ((blank_sparse D).flags ..)
  exact ⟨T,t.symm,b⟩

end Cell
end OAI.NumberTheory.Langlands.DG
