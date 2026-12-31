module

public import OAI.NumberTheory.Langlands.DG.Curry
public import OAI.NumberTheory.Langlands.DG.Diag.DiagExt

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open Diag Shape.Box

variable (K L : Shape) (D : DGCat)

theorem vert_curry (i : K.Obj) :
    (vert (L ⤇ D) i).comp (curry K L D) = (L.inr i).pull D := by
  refine Strict.ext (fun _ => rfl) ?_
  intro _ _ p
  refine hom_heq rfl rfl ?_
  intro _ _ x
  rw [Strict.comp_map,vert_map,eval_curry,Shape.Hom.eval_pull,Shape.inr_map]

theorem inr_uncurry (i : K.Obj) :
    ((L.inr i).pull D).comp (uncurry K L D) = vert (L ⤇ D) i := by
  refine strict_ext (fun _ => rfl) ?_ ?_
  · intro f _ _ x
    rw [Strict.comp_obj,Shape.Hom.pull_on,Shape.inr_map,uncurry_on_point]
    rfl
  · intro _ _ p _ _ x
    rw [Strict.comp_map,Shape.Hom.eval_pull,Shape.inr_map,eval_uncurry,vert_map]

theorem uncurry_curry :
    (uncurry K L D).comp (curry K L D) = Strict.id _ := by
  refine tensor_strict_ext (fun _ _ _ => rfl) ?_ ?_ ?_
  · intro f i _ _ x
    rw [Strict.comp_obj,uncurry_on_point]
    have h := (L.inr i).pull_on f x
    rw [Shape.inr_map] at h
    exact heq_of_eq h
  · intro _ _ _ _ _ _ h _
    rw [Strict.comp_obj,uncurry_on _ _ h,curry_on _ _ h]
    rfl
  · intro _ _ _ _ _ _ _ _ _
    rw [Strict.comp_map,eval_uncurry,eval_curry]
    rfl

theorem curry_uncurry :
    (curry K L D).comp (uncurry K L D) = Strict.id _ := by
  let F := (curry K L D).comp (uncurry K L D)
  have o (f) (i) : (F.obj f).ob i = f.ob i :=
    congrArg (fun G => Strict.obj G f) (inr_uncurry K L D i)
  have h (f) : F.obj f = f := by
    refine ext_ker (o f) ?_
    intro i k a ha
    refine hom_heq (o f i) (o f k) ?_
    intro _ _ x
    change eval (((curry K L D).obj ((uncurry K L D).obj f)).on a) x ≍ eval (f.on a) x
    rw [curry_on _ _ ha,uncurry_on _ _ ha]
  refine Strict.ext h ?_
  intro f g p
  rw [Strict.id_map]
  refine hom_heq (h f) (h g) ?_
  intro i k a
  refine hom_heq (o f i) (o g k) ?_
  intro _ _ x
  rw [Strict.comp_map,eval_curry,eval_uncurry]

end OAI.NumberTheory.Langlands.DG
