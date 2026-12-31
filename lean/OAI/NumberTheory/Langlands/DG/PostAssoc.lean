module

public import OAI.NumberTheory.Langlands.DG.Post
public import OAI.NumberTheory.Langlands.DG.CurryAssoc

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


/-!
Enhanced postcomposition and iterated diagrams.
-/

open Strict

variable (K L : Shape) (C : DGCat.{0}) (D : DGCat)

theorem post_uncurry_postFunctor :
    ((uncurry K L D).post (K ⤇ L ⤇ C).bar).comp
      ((postFunctor K (L ⤇ C) (L ⤇ D)).comp (postFunctor L C D)) =
      ((uncurry K L C).enh.pre (K.tensor L ⤇ D)).comp
        (postFunctor (K.tensor L) C D) := by
  apply uncurry_cancel
  rw [pre_postFunctor,Family.uncurry_comp,enh,← comp_obj,
    ← comp_assoc,uncurry_uncurry,uncurry_uncurry,
    comp_obj,comp_obj,DGCat.Obj.pull_pre]
  rw [comp_assoc]
  apply congrArg
  rw [comp_assoc,← comp_assoc (postFunctor L C D),postFunctor_family K,
    Family.uncurry_comp,pre_postFunctor,Family.uncurry_comp]


theorem Strict.post_pre {A : DGCat} {B : DGCat} {C : DGCat.{0}} {K : Shape}
    (F : Strict A B) (s : Diag K C) :
    (F.post K).comp (s.pre A) = (s.pre B).comp (F.post C.bar) :=
  F.post_pull s.barMap

theorem post_curry_postFunctor :
    ((curry K L D).post (K.tensor L ⤇ C).bar).comp
      (postFunctor (K.tensor L) C D) =
      ((curry K L C).enh.pre (K ⤇ L ⤇ D)).comp
        ((postFunctor K (L ⤇ C) (L ⤇ D)).comp (postFunctor L C D)) := by
  have e := congrArg ((curry K L C).enh.pre (K.tensor L ⤇ D)).comp
    (post_uncurry_postFunctor K L C D).symm
  rw [← comp_assoc,← DGCat.Obj.comp_pre,← comp_enh,uncurry_curry,id_enh,
    DGCat.Obj.eta_pre,id_comp] at e
  rw [e,← comp_assoc,post_pre,comp_assoc]
  apply congrArg
  rw [← comp_assoc,← comp_post,curry_uncurry,
    id_post,id_comp]

namespace DGCat.Obj

variable {C D}

theorem post_uncurry_post (F : Enh C D) :
    ((uncurry K L D).post (K ⤇ L ⤇ C).bar).obj ((F.post L).post K) =
      (F.post (K.tensor L)).comp (uncurry K L C).enh := by
  rw [comp, ← postFunctor_obj _ K, ← postFunctor_obj _ L, ← postFunctor_obj,
    ← comp_obj (postFunctor L C D), ← comp_obj,
    post_uncurry_postFunctor, comp_obj]

theorem post_curry_post (F : Enh C D) :
    ((curry K L D).post (K.tensor L ⤇ C).bar).obj (F.post (K.tensor L)) =
      ((F.post L).post K).comp (curry K L C).enh := by
  rw [comp, ← postFunctor_obj _ K, ← postFunctor_obj _ L, ← postFunctor_obj,
    ← comp_obj, post_curry_postFunctor, comp_obj, comp_obj]

end DGCat.Obj
end OAI.NumberTheory.Langlands.DG
