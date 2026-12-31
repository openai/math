module

public import OAI.NumberTheory.Langlands.DG.Straight.Swap
public import OAI.NumberTheory.Langlands.DG.First

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


namespace Straight

open DGCat Diag Shape

variable {C : DGCat.{0}} {D : DGCat} {K : Shape}

structure Rigid (F : Enh C D) : Prop where
  edge {i j} (a : C.bar.edge i j) : F.on a = F.first (C.eta.on a)
  id (i) : F.first (C.id i) = D.id _
  comp {i j k} (g : C.hom j k) (f : C.hom i j) :
    F.first (C.comp g f) = D.comp (F.first g) (F.first f)

theorem rigid_iff (F : Enh C D) : Rigid F ↔ ∃ G : Strict C D, G.enh = F := by
  constructor
  · intro r
    let G : Strict C D := ⟨F.ob,F.first,r.id,r.comp⟩
    refine ⟨G, Diag.ext rfl (fun a => heq_of_eq ?_)⟩
    rw [G.enh_on, r.edge]
  · rintro ⟨G,rfl⟩
    exact
      { edge := by intros; rw [G.enh_on,G.enh_first]
        id := by intros; rw [G.enh_first,G.map_id]; rfl
        comp := by intros; rw [G.enh_first,G.map_comp,G.enh_first,G.enh_first] }

variable {X : Enh C (K ⤇ D)}

theorem eval_first {i j} (f : C.hom i j) (k : K.Obj) :
    (vert D k).map (X.first f) = (((vert D k).post C.bar).obj X).first f :=
  ((vert D k).post_on X (C.single f)).symm

theorem Tight.first (t : Tight X) {i j} (f : C.hom i j) : Thin (X.first f) :=
  t (C.single f)

theorem Tight.rigid (t : Tight X)
    (h : ∀ k, Rigid (((vert D k).post C.bar).obj X)) : Rigid X where
  edge a := (t a).ext (t.first _) (fun k => by
    rw [← Strict.post_on,eval_first]; exact (h k).edge a)
  id _ := (t.first _).ext (thin_id _) (fun k => by
    rw [eval_first,Strict.map_id]; exact (h k).id _)
  comp g f := by
    induction g using Gr.induction with
    | add _ _ e e' =>
      rw [map_add,LinearMap.add_apply,map_add,e,e',map_add,map_add,LinearMap.add_apply]
    | pure _ g d =>
      apply (t.first _).ext ((t.first g).comp (t.first f) (X.first.deg d))
      intro k
      rw [eval_first,Strict.map_comp,eval_first,eval_first]
      exact (h k).comp ..

theorem rigid_swap {Y : Diag K (C ⇉ D)} (t : Tight Y) (h : ∀ k, Rigid (Y.ob k)) :
    Rigid ((swapDiag K C.bar D).obj Y) := by
  apply t.swap.rigid
  intro k
  rw [← Strict.comp_obj,post_vert_swap]
  exact h k

end Straight
end OAI.NumberTheory.Langlands.DG
