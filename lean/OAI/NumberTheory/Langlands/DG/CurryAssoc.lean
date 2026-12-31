module

public import OAI.NumberTheory.Langlands.DG.Shape.AssocShape
public import OAI.NumberTheory.Langlands.DG.CurryNat

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


/-!
Triple uncurrying.
-/

open Diag Shape.Box Strict

theorem Shape.unassoc_inr (K L M : Shape) (i : K.Obj) :
    (K.unassoc L M).comp ((L.tensor M).inr i) = (L.inr i).tensor (.id M) := by
  refine Hom.ext (fun _ => rfl) ?_
  rintro ⟨j,k⟩ ⟨l,m⟩ x
  apply heq_of_eq
  induction x using Gr.tensor_induction with
  | add _ _ h k => rw [map_add,map_add,h,k]
  | pair _ b _ _ c =>
    change (K.unassoc L M).map (((L.tensor M).inr i).map (pair L M b c)) =
      ((L.inr i).tensor (.id M)).map (pair L M b c)
    rw [inr_map,unassoc_pair,Hom.tensor_pair,inr_map]; rfl

theorem uncurry_uncurry (K L M : Shape) (D : DGCat) :
    (uncurry K (L.tensor M) D).comp ((uncurry L M D).post K) =
      ((K.unassoc L M).pull D).comp
        ((uncurry (K.tensor L) M D).comp (uncurry K L (M ⤇ D))) := by
  let F := (uncurry K (L.tensor M) D).comp ((uncurry L M D).post K)
  let G := ((K.unassoc L M).pull D).comp
    ((uncurry (K.tensor L) M D).comp (uncurry K L (M ⤇ D)))
  have point (i : K.Obj) : (((L.tensor M).inr i).pull D).comp F =
      (((L.tensor M).inr i).pull D).comp G := by
    unfold F G
    rw [← comp_assoc,inr_uncurry,vert_post,
      ← comp_assoc,← Shape.Hom.comp_pull,Shape.unassoc_inr,
      ← comp_assoc,← uncurry_pull_left,comp_assoc,inr_uncurry]

  change F = G
  refine tensor_strict_ext (fun _ _ _ => rfl) ?_ ?_ ?_
  · intro f i j l x
    have h : ((((L.tensor M).inr i).pull D).obj (F.obj f)).on x ≍
        ((((L.tensor M).inr i).pull D).obj (G.obj f)).on x := by
      rw [← comp_obj,← comp_obj,point]
    rw [Shape.Hom.pull_on,Shape.Hom.pull_on,Shape.inr_map] at h
    exact h
  · rintro f i j ⟨k,l⟩ ⟨p,q⟩ a ha x
    apply heq_of_eq
    induction x using Gr.tensor_induction with
    | add _ _ h k => rw [map_add,map_add,map_add,h,k]
    | pair _ b =>
      have hab : (K.tensor L).eps (pair K L a b) = 0 := by rw [eps_pair,ha,zero_mul]
      unfold F G
      dsimp only [comp_obj]
      rw [uncurry_on _ _ ha,post_on,eval_uncurry,Shape.Hom.pull_on,Shape.unassoc_pair,
        uncurry_on _ _ hab,uncurry_on _ _ ha]
  · rintro f g z i j ⟨k,l⟩ ⟨p,q⟩ a x
    apply heq_of_eq
    induction x using Gr.tensor_induction with
    | add _ _ h k => rw [map_add,map_add,map_add,h,k]
    | pair =>
      unfold F G
      rw [Strict.comp_map,eval_uncurry,eval_post,eval_uncurry,
        Strict.comp_map,Shape.Hom.eval_pull,Shape.unassoc_pair,
        Strict.comp_map,eval_uncurry,eval_uncurry]

end OAI.NumberTheory.Langlands.DG
