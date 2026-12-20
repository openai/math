module
public import OAI.NumberTheory.RankCircuits.HX.Quotient

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

open HX Obj NSA

namespace Crochet

variable {G : Scale} {k : Sig G} {C : HX G k} {A B : k.Wire}

/-- A quotient zone for relaying a wire. -/
@[implicit_reducible] def via (Y T : C.Zone B) : C.Obj := ⟨_,Y ⊔ T,T,le_sup_right⟩

@[legal] lemma legal_via : Legal (@via G k C) := by unfold via; legal

lemma enter (Y T : C.Zone B) : Descends Y.obj (via Y T) (Knobs.id _) :=
  ⟨Zone.image_le_iff.mpr (fun _ h => by rw [act_id]; exact (show Y ≤ (via Y T).num from le_sup_left) h),
    by simp [Zone.obj]⟩

lemma approach {X : C.Zone A} {Y T : C.Zone B} {f : k.Arr A B} (h : X.image f ≤ Y ⊔ T) :
    Descends X.obj (via Y T) f := ⟨h, by simp [Zone.obj]⟩

/-- Can identify Y with (Y ⊔ T)/T when Y,T disjoint. -/
lemma access {Y T : C.Zone B} (e : Y ⊓ T = ⊥) : (enter Y T).hom.Bijective := by
  apply Hom.Injective.bijective
  · rw [Hom.injective_iff]
    intro x
    induction x using El.ind
    rename_i p h
    rw [Descends.hom_view,Obj.view_eq_zero, Obj.view_eq_zero,act_id]
    intro t
    exact (show Y ⊓ T ≤ Y.obj.den from e.le) (Zone.mem_inf.mpr ⟨h,t⟩)
  · rw [Zone.dim_obj]
    change (Y ⊔ T).dim - T.dim ≤ Y.dim
    have d := Y.dim_inf_add_sup T
    rw [e,Zone.dim_bot] at d
    linarith

/-- Restrict a wire and trim along `T`. -/
def baste (X : C.Zone A) (Y T : C.Zone B) (f : k.Arr A B)
    (e : Y ⊓ T = ⊥) (h : X.image f ≤ Y ⊔ T) :
    X.obj ⟶ₕ Y.obj :=
  ((enter Y T).hom.inv (access e)).comp (approach h).hom

@[legal] lemma legal_baste : Legal (@baste G k C) := by unfold baste; legal

/-- Trimming does nothing if image already in Y. -/
lemma baste_eq {X : C.Zone A} {Y T : C.Zone B} {f : k.Arr A B}
    (e : Y ⊓ T = ⊥) (h : X.image f ≤ Y ⊔ T) (l : X.image f ≤ Y) :
    baste X Y T f e h = X.map Y f l := by
  ext x
  apply (access e).1
  simp only [baste,Hom.comp_apply,Hom.apply_inv]
  induction x using El.ind
  simp [Zone.map]
