module

public import OAI.NumberTheory.Langlands.DG.CurryEquiv
public import OAI.NumberTheory.Langlands.DG.Shape.Hom.TensorMap

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

universe u v
open Diag Shape.Box

variable {K L K' L' : Shape}

theorem uncurry_pull_left (r : K.Hom K') (L : Shape) (D : DGCat) :
    (uncurry K L D).comp (r.pull (L ⤇ D)) =
      ((r.tensor (.id L)).pull D).comp (uncurry K' L D) := by
  refine tensor_strict_ext (fun _ _ _ => rfl) ?_ ?_ ?_
  · intro f i _ _ x
    rw [Strict.comp_obj,Strict.comp_obj,uncurry_on_point,Shape.Hom.pull_on,
        Shape.Hom.tensor_pair,r.map_point,uncurry_on_point]
    rfl
  · intro f _ _ _ _ a ha x
    rw [Strict.comp_obj,Strict.comp_obj,uncurry_on _ _ ha,Shape.Hom.pull_on,
        Shape.Hom.pull_on,Shape.Hom.tensor_pair,
        uncurry_on _ _ ((r.map_eps a).trans ha)]
    rfl
  · intro _ _ p _ _ _ _ a x
    rw [Strict.comp_map,Strict.comp_map,eval_uncurry,Shape.Hom.eval_pull,
        Shape.Hom.eval_pull,Shape.Hom.tensor_pair,eval_uncurry]
    rfl

theorem uncurry_pull_right (s : L.Hom L') (K : Shape) (D : DGCat) :
    (uncurry K L D).comp ((s.pull D).post K) =
      (((Shape.Hom.id K).tensor s).pull D).comp (uncurry K L' D) := by
  refine tensor_strict_ext (fun _ _ _ => rfl) ?_ ?_ ?_
  · intro f i _ _ x
    rw [Strict.comp_obj,Strict.comp_obj,uncurry_on_point,Shape.Hom.pull_on,
        Shape.Hom.tensor_pair,(Shape.Hom.id K).map_point,uncurry_on_point]
    exact heq_of_eq (s.pull_on _ x)

  · intro f _ _ _ _ a ha x
    rw [Strict.comp_obj,Strict.comp_obj,uncurry_on _ _ ha,Strict.post_on,
        Shape.Hom.eval_pull,Shape.Hom.pull_on,Shape.Hom.tensor_pair,
        uncurry_on _ _ (((Shape.Hom.id K).map_eps a).trans ha)]
    rfl
  · intro _ _ p _ _ _ _ a x
    rw [Strict.comp_map,Strict.comp_map,eval_uncurry,Strict.eval_post,
        Shape.Hom.eval_pull,Shape.Hom.eval_pull,Shape.Hom.tensor_pair,eval_uncurry]
    rfl

theorem uncurry_post {C : DGCat.{u}} {D : DGCat.{v}}
    (F : Strict C D) (K L : Shape) :
    (uncurry K L D).comp ((F.post L).post K) =
      (F.post (K.tensor L)).comp (uncurry K L C) := by
  refine tensor_strict_ext (fun _ _ _ => rfl) ?_ ?_ ?_
  · intro f i _ _ x
    rw [Strict.comp_obj,Strict.comp_obj,uncurry_on_point,F.post_on,uncurry_on_point]
    exact heq_of_eq (F.post_on _ x)
  · intro f _ _ _ _ a ha x
    rw [Strict.comp_obj,Strict.comp_obj,uncurry_on _ _ ha,Strict.post_on,Strict.eval_post,
      F.post_on,uncurry_on _ _ ha]
  · intro _ _ p _ _ _ _ a x
    rw [Strict.comp_map,Strict.comp_map,eval_uncurry,Strict.eval_post,
      Strict.eval_post,Strict.eval_post,eval_uncurry]

theorem inl_uncurry (K L : Shape) (D : DGCat) (j : L.Obj) :
    ((K.inl j).pull D).comp (uncurry K L D) = (vert D j).post K := by
  have h (f) :
      (((K.inl j).pull D).comp (uncurry K L D)).obj f = ((vert D j).post K).obj f := by
    refine ext_ker (fun _ => rfl) ?_
    intro _ _ a ha
    rw [Strict.comp_obj,Shape.Hom.pull_on,Shape.inl_map,uncurry_on _ _ ha,
      Strict.post_on,vert_map]
  refine Strict.ext h ?_
  intro f g p
  refine hom_heq (h f) (h g) ?_
  intro _ _ a
  rw [Strict.comp_map,Shape.Hom.eval_pull,Shape.inl_map,eval_uncurry,
    Strict.eval_post,vert_map]

theorem uncurry_cancel {C : DGCat.{u}} {D : DGCat.{v}}
    {F G : Strict C (K ⤇ L ⤇ D)}
    (h : (uncurry K L D).comp F = (uncurry K L D).comp G) : F = G := by
  have t := congrArg ((curry K L D).comp) h
  rwa [← Strict.comp_assoc, ← Strict.comp_assoc, curry_uncurry,
    Strict.id_comp, Strict.id_comp] at t

theorem curry_pull_left (r : K.Hom K') (L : Shape) (D : DGCat) :
    (curry K L D).comp ((r.tensor (.id L)).pull D) =
      (r.pull (L ⤇ D)).comp (curry K' L D) := by
  apply uncurry_cancel
  rw [← Strict.comp_assoc,uncurry_curry,Strict.id_comp,← Strict.comp_assoc,
    uncurry_pull_left,Strict.comp_assoc,uncurry_curry,Strict.comp_id]

theorem curry_pull_right (s : L.Hom L') (K : Shape) (D : DGCat) :
    (curry K L D).comp (((Shape.Hom.id K).tensor s).pull D) =
      ((s.pull D).post K).comp (curry K L' D) := by
  apply uncurry_cancel
  rw [← Strict.comp_assoc,uncurry_curry,Strict.id_comp,← Strict.comp_assoc,
    uncurry_pull_right,Strict.comp_assoc,uncurry_curry,Strict.comp_id]

theorem curry_post {C : DGCat.{u}} {D : DGCat.{v}}
    (F : Strict C D) (K L : Shape) :
    (curry K L D).comp (F.post (K.tensor L)) =
      ((F.post L).post K).comp (curry K L C) := by
  apply uncurry_cancel
  rw [← Strict.comp_assoc,uncurry_curry,Strict.id_comp,← Strict.comp_assoc,
    uncurry_post,Strict.comp_assoc,uncurry_curry,Strict.comp_id]

theorem post_vert_curry (K L : Shape) (D : DGCat) (j : L.Obj) :
    ((vert D j).post K).comp (curry K L D) = (K.inl j).pull D := by
  rw [← inl_uncurry K L D j, Strict.comp_assoc,uncurry_curry,Strict.comp_id]

end OAI.NumberTheory.Langlands.DG
