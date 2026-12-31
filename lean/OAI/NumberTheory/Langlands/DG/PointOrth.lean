module

public import OAI.NumberTheory.Langlands.DG.FullStable
public import OAI.NumberTheory.Langlands.DG.DGReflect
public import OAI.NumberTheory.Langlands.DG.ShiftH
public import OAI.NumberTheory.Langlands.DG.SwapDiag

/-!
# Pointwise orthogonality and reflections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory Limits

namespace Diag

variable {D : DGCat} [Stable D] {P : D.Obj → Prop} {K : Shape} {X Y : Diag K D}

lemma lorth (h : D.triCat.Stable P)
    (hx : ∀ i, D.triCat.lorth P (X.ob i)) (hy : ∀ i, P (Y.ob i))
    (f : X ⟶ Y) : f = 0 := by
  have s : Subsingleton (X ⟶ Y) :=
    orthogonal X Y (fun i j n => by
      let t := D.shift (Y.ob j) n
      have hm := hx i t.obj ((t.stable_iff h).mpr (hy j))
      exact ⟨fun a b => (t.target _).injective ((hm _).trans (hm _).symm)⟩) 0
  exact Subsingleton.elim ..

lemma rorth (h : D.triCat.Stable P)
    (hx : ∀ i, P (X.ob i)) (hy : ∀ i, D.triCat.rorth P (Y.ob i))
    (f : X ⟶ Y) : f = 0 :=
  lorth h.rorth (fun i _ hy => hy _ (hx i)) hy f

lemma exists_reflect (h : D.triCat.Stable P)
    (Z : K.Obj → D.Obj) (a : ∀ i, X.ob i ⟶ Z i) (hz : ∀ i, P (Z i))
    (ha : ∀ i W, P W → Function.Bijective (fun f : Z i ⟶ W => a i ≫ f)) :
    ∃ (Y : Diag K D) (u : X ⟶ Y), Y.ob = Z ∧ ∀ i, atV u i ≍ a i := by
  have := D.stable_full h
  have := (D.ι_qff P).full
  have := (D.ι_qff P).faithful
  obtain ⟨Y,u,e,he⟩ := (D.ι P).exists_reflect X (fun i => ⟨_,hz i⟩) a
    (fun i W => (ha i W.1 W.2).comp ⟨(D.ι P).h.map_injective, (D.ι P).h.map_surjective⟩)
  exact ⟨_, u, funext (fun i => congrArg (·.1) (congrFun e i)), he⟩

lemma exists_coreflect (h : D.triCat.Stable P)
    (Z : K.Obj → D.Obj) (a : ∀ i, Z i ⟶ X.ob i) (hz : ∀ i, P (Z i))
    (ha : ∀ i W, P W → Function.Bijective (fun f : W ⟶ Z i => f ≫ a i)) :
    ∃ (Y : Diag K D) (u : Y ⟶ X), Y.ob = Z ∧ ∀ i, atV u i ≍ a i := by
  have := D.stable_full h
  have := (D.ι_qff P).full
  have := (D.ι_qff P).faithful
  obtain ⟨Y,u,e,he⟩ := (D.ι P).exists_coreflect X (fun i => ⟨_,hz i⟩) a
    (fun i W => (ha i W.1 W.2).comp ⟨(D.ι P).h.map_injective, (D.ι P).h.map_surjective⟩)
  exact ⟨_, u, funext (fun i => congrArg (·.1) (congrFun e i)), he⟩

end Diag

variable {D : DGCat} {K L : Shape}

instance swap_faithful : (swapDiag K L D).h.Faithful := by
  suffices ((swapDiag K L D).h ⋙ (swapDiag L K D).h).Faithful from
    Functor.Faithful.of_comp _ (swapDiag L K D).h
  rw [← Strict.comp_h, swapDiag_swapDiag, Strict.id_h]
  infer_instance

lemma ob_swap (X : Diag K (L ⤇ D)) (i : L.Obj) :
    ((swapDiag K L D).obj X).ob i = ((vert D i).post K).obj X :=
  congrArg (fun F => Strict.obj F X) (vert_swap K L D i)

lemma obj_swap_surjective : Function.Surjective (swapDiag K L D).obj :=
  fun X => ⟨(swapDiag L K D).obj X,
    congrArg (fun F => Strict.obj F X) (swapDiag_swapDiag L K D)⟩

lemma post_vert_swap_obj (X : Diag K (L ⤇ D)) (i : K.Obj) :
    ((vert D i).post L).obj ((swapDiag K L D).obj X) = X.ob i :=
  congrArg (fun F => Strict.obj F X) (post_vert_swap K L D i)

lemma Strict.map_prop {C E : DGCat} (P : ∀ {A B : E.Obj}, (A ⟶ B) → Prop)
    {G : Strict D E} {F : Strict C D} {H : Strict C E}
    (e : G.comp F = H) {X Y} (f : X ⟶ Y) :
    P (G.h.map (F.h.map f)) ↔ P (H.h.map f) := by
  subst H
  rw [Strict.comp_h_map]

lemma post_vert_swap_prop (P : ∀ {A B : Diag L D}, (A ⟶ B) → Prop)
    {X Y : Diag K (L ⤇ D)} (f : X ⟶ Y) (i : K.Obj) :
    P (((vert D i).post L).h.map ((swapDiag K L D).h.map f)) ↔
    P (atV f i) :=
  Strict.map_prop P (post_vert_swap K L D i) f

end OAI.NumberTheory.Langlands.DG
