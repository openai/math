module

public import OAI.NumberTheory.Langlands.DG.Cell.Triangular
public import OAI.NumberTheory.Langlands.DG.DGCat.CycleComp
public import OAI.NumberTheory.Langlands.DG.DGVertex

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


open Diag

variable {C : DGCat} {x y : Diag K C} (f : (K ⤇ C).Z x y) (w : Diag K C)

theorem act_pre (p : Raw y w) :
    act ((K ⤇ C).preChain f w) p = conv p (co f.1) := by
  obtain ⟨p,rfl⟩ := (co (f := y) (g := w)).surjective p
  rw [act_co,(K ⤇ C).preChain_apply,co_comp]

theorem triangular_pre :
    Triangular ((K ⤇ C).preChain f w)
      (fun i j => C.preChain ((vert C i).zmap f) (w.ob j)) := by
  have df : Deg 0 (co f.1) := deg_co_iff.mpr f.2.1
  constructor
  · intro p _ n h
    rw [show (fun i => act ((K ⤇ C).preChain f w) (p i)) = _
      from funext (fun i => act_pre f w (p i)), act_pre]
    simpa only [add_zero] using h.prod (.const df)
  · intro p i
    rw [act_pre,conv_point]; rfl
  · intro p _ _ _ _ _ _ H _ np
    rw [act_pre,H.left df np,zero_mul,sign_zero,one_smul]
    rfl

theorem act_post (p : Raw w x) :
    act ((K ⤇ C).postChain f w) p = conv (co f.1) p := by
  obtain ⟨p,rfl⟩ := (co (f := w) (g := x)).surjective p
  rw [act_co,(K ⤇ C).postChain_apply,co_comp]

theorem triangular_post :
    Triangular ((K ⤇ C).postChain f w)
      (fun i j => C.postChain ((vert C j).zmap f) (w.ob i)) := by
  have df : Deg 0 (co f.1) := deg_co_iff.mpr f.2.1

  constructor
  · intro p _ n h
    rw [show (fun i => act ((K ⤇ C).postChain f w) (p i)) = _
      from funext (fun i => act_post f w (p i)), act_post]
    simpa only [zero_add] using (Arrives.const df).prod h
  · intro p i
    rw [act_post,conv_point]; rfl
  · intro p _ _ _ _ _ _ H hp np
    rw [act_post,H.right _ hp np]; rfl

end Cell
end OAI.NumberTheory.Langlands.DG
