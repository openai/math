module

public import OAI.NumberTheory.Langlands.DG.Family
public import OAI.NumberTheory.Langlands.DG.Copy

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

universe u v

variable {A C : DGCat.{0}} {D : DGCat.{u}} {E : DGCat.{v}} {K L : Shape}

namespace DGCat.Obj

/-- The induced enhanced functor on diagrams. Definitionally on objects this
is the already-defined composition. -/
@[instance_reducible]
def post (F : Enh C D) (K : Shape) : Enh (K ⤇ C) (K ⤇ D) :=
  Diag.withOb ((Family.comp (K ⤇ C).eta D).obj F) F.comp
    (funext fun x => congrArg (fun G => Strict.obj G F) (Family.vert_comp _ D x))

theorem post_ob (F : Enh C D) (f : Diag K C) :
    (F.post K).ob f = F.comp f := rfl

theorem post_family (F : Enh C D) (K : Shape) :
    F.post K = (Family.comp (K ⤇ C).eta D).obj F :=
  Diag.withOb_eq ..

end DGCat.Obj

/-- Strict dependence on the functor. -/
@[instance_reducible]
def postFunctor (K : Shape) (C : DGCat.{0}) (D : DGCat) :
    Strict (C ⇉ D) ((K ⤇ C) ⇉ (K ⤇ D)) :=
  Strict.withObj (Family.comp (K ⤇ C).eta D) (fun F => F.post K)
    (funext fun F => (F.post_family _).symm)

theorem postFunctor_family (K : Shape) (C : DGCat.{0}) (D : DGCat) :
    postFunctor K C D = Family.comp (K ⤇ C).eta D :=
  Strict.withObj_eq ..

theorem postFunctor_obj (F : Enh C D) (K : Shape) :
    (postFunctor K C D).obj F = F.post K := rfl

theorem vert_postFunctor (f : Diag K C) (D : DGCat) :
    (vert (K ⤇ D) (K := (K ⤇ C).bar) f).comp (postFunctor K C D) = f.pre D := by
  rw [postFunctor_family,Family.vert_comp]
  rfl

/-- Defining characteristic of enhanced postcomposition. -/
theorem pre_postFunctor (s : Diag L (K ⤇ C)) (D : DGCat) :
    (s.pre (K ⤇ D)).comp (postFunctor K C D) = Family.comp s D := by
  rw [postFunctor_family,DGCat.Obj.pre,Family.left_comp,s.pull_eta]

theorem post_vert_postFunctor (K : Shape) (j : K.Obj) (C : DGCat.{0}) (D : DGCat) :
    ((vert D j).post (K ⤇ C).bar).comp (postFunctor K C D) =
      (vert C j).enh.pre D := by
  rw [postFunctor_family,Family.post_vert_comp]
  rfl

theorem post_pull_postFunctor (r : L.Hom K) (C : DGCat.{0}) (D : DGCat) :
    ((r.pull D).post (K ⤇ C).bar).comp (postFunctor K C D) =
      ((r.pull C).enh.pre (L ⤇ D)).comp (postFunctor L C D) := by
  rw [pre_postFunctor,postFunctor_family,Family.right_comp]
  rfl

namespace DGCat.Obj

theorem vert_post (F : Enh C D) (j : K.Obj) :
    ((vert D j).post (K ⤇ C).bar).obj (F.post K) = F.comp (vert C j).enh := by
  rw [← postFunctor_obj, ← Strict.comp_obj,post_vert_postFunctor]
  rfl

theorem pull_post (F : Enh C D) (r : L.Hom K) :
    ((r.pull D).post (K ⤇ C).bar).obj (F.post K) =
      (F.post L).comp (r.pull C).enh := by
  rw [← postFunctor_obj, ← Strict.comp_obj,post_pull_postFunctor,Strict.comp_obj,postFunctor_obj]
  rfl

theorem uncurry_post_comp (F : Enh C D) (s : Diag L (K ⤇ C)) :
    (uncurry L K D).obj ((F.post K).comp s) = F.comp ((uncurry L K C).obj s) := by
  change ((uncurry L K D).comp ((s.pre _).comp (postFunctor K C D))).obj F = _
  rw [pre_postFunctor,Family.uncurry_comp]
  rfl

theorem uncurry_post (F : Enh C D) (K : Shape) :
    (uncurry _ _ _).obj (F.post K) =
      F.comp ((uncurry (K ⤇ C).bar K C).obj (K ⤇ C).eta) := by
  simpa only [comp_eta] using F.uncurry_post_comp (K ⤇ C).eta

end DGCat.Obj

theorem uncurry_injective (K L : Shape) (D : DGCat) :
    Function.Injective (uncurry K L D).obj :=
  Function.LeftInverse.injective (g := (curry K L D).obj) (fun f =>
    congrArg (fun F => Strict.obj F f) (curry_uncurry K L D))

namespace DGCat.Obj

theorem eta_post (C : DGCat.{0}) (K : Shape) :
    C.eta.post K = (K ⤇ C).eta := by
  apply uncurry_injective
  rw [uncurry_post,eta_comp]

theorem comp_post (G : Enh C D) (F : Enh A C) (K : Shape) :
    (G.comp F).post K = (G.post K).comp (F.post K) := by
  apply uncurry_injective
  rw [uncurry_post_comp,uncurry_post,uncurry_post,comp_assoc]

end DGCat.Obj

theorem Strict.enh_post (F : Strict C D) (K : Shape) :
    F.enh.post K = (F.post K).enh := by
  apply uncurry_injective
  rw [DGCat.Obj.uncurry_post,enh_comp]
  conv_rhs =>
    rw [enh, ← Strict.comp_obj, uncurry_post, Strict.comp_obj]

end OAI.NumberTheory.Langlands.DG
