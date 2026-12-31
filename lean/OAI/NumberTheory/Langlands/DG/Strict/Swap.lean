module

public import OAI.NumberTheory.Langlands.DG.Strict.Both
public import OAI.NumberTheory.Langlands.DG.Strict.ChangeReflection
public import OAI.NumberTheory.Langlands.DG.SwapDiag
public import OAI.NumberTheory.Langlands.DG.StableDiag

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

namespace Strict

variable {C D E : DGCat}

theorem Coreflects.cancel {F : Strict C D} {G : Strict D E} {X Y}
    {u : (G.comp F).obj Y ⟶ X}
    (r : (G.comp F).Coreflects u) (a : F.h.IsEquivalence) :
    G.Coreflects (Y := F.obj Y) u := by
  let e : (G.comp F).h ⋙ 𝟭 _ ≅ F.h ⋙ G.h := eqToIso (by rw [Functor.comp_id, comp_h])
  have h := r.change F.h (𝟭 _) e
  simp [e] at h
  erw [Category.id_comp] at h
  exact h

theorem Reflects.cancel {F : Strict C D} {G : Strict D E} {X Y}
    {u : X ⟶ (G.comp F).obj Y}
    (r : (G.comp F).Reflects u) (a : F.h.IsEquivalence) :
    G.Reflects (Y := F.obj Y) u := by
  let e : (G.comp F).h ⋙ 𝟭 _ ≅ F.h ⋙ G.h := eqToIso (by rw [Functor.comp_id, comp_h])
  have h := r.change F.h (𝟭 _) e
  simp [e] at h
  exact h

theorem swap_equiv (K L : Shape) (C : DGCat) : (swapDiag K L C).h.IsEquivalence :=
  .mk' (swapDiag L K C).h
    (eqToIso (by rw [← comp_h, swapDiag_swapDiag, id_h]))
    (eqToIso (by rw [← comp_h, swapDiag_swapDiag, id_h]))

/-- A square preserving universal arrows both ways, when the displayed
arrows match up on the nose. -/
structure Pointwise {B : DGCat} (F : Strict B C) (G : Strict D E)
    (H : Strict B D) (J : Strict C E) : Prop where
  left {X Y} (u : X ⟶ F.obj Y) (v : J.obj X ⟶ G.obj (H.obj Y)) :
    F.Reflects u → v ≍ J.h.map u → G.Reflects v
  right {X Y} (u : F.obj Y ⟶ X) (v : G.obj (H.obj Y) ⟶ J.obj X) :
    F.Coreflects u → v ≍ J.h.map u → G.Coreflects v

variable [Stable C] {K : Shape}

private theorem post_point {G : Strict C D} (h : G.Both) {L : Shape} (l : L.Obj)
    (S : Strict E (L ⤇ C)) (a : S.h.IsEquivalence) :
    Pointwise ((G.post L).comp S) G ((vert C l).comp S) (vert D l) := by
  constructor
  · intro X Y u v r e
    have eq : v = atV u l := eq_of_heq e
    rw [eq]
    exact (r.cancel a).vertex (fun _ => h.reflect _) l
  · intro X Y u v r e
    have eq : v = atV u l := eq_of_heq e
    rw [eq]
    exact (r.cancel a).vertex (fun _ => h.coreflect _) l

theorem Both.pointwise (i : K.Obj) (h : (vert C i).Both) {L : Shape} (l : L.Obj) :
    Pointwise (vert (L ⤇ C) i) (vert C i) ((vert C l).post K) (vert C l) := by
  rw [← post_vert_swap, ← vert_swap K L C l]
  exact post_point h l _ (swap_equiv ..)

theorem Both.vert (i : K.Obj) (h : (vert C i).Both) (L : Shape) :
    (vert (L ⤇ C) i).Both := by
  rw [← post_vert_swap]
  exact (h.post L).comp (both_equiv (swap_equiv ..))

theorem Both.swap_pull {K' : Shape} (r : K.Hom K') (h : (r.pull C).Both) (L : Shape) :
    (r.pull (L ⤇ C)).Both := by
  have v := ((both_equiv (swap_equiv L K C)).comp (h.post L)).comp
    (both_equiv (swap_equiv K' L C))
  rw [comp_assoc, ← swap_pull_left, ← comp_assoc, swapDiag_swapDiag, id_comp] at v
  exact v

end Strict
end OAI.NumberTheory.Langlands.DG
