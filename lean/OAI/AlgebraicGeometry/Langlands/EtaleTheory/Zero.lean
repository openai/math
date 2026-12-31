module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Sh
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Descent

/-! # Sections and degree zero cohomology -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Function

variable {X : Spc}

namespace Psh

variable (S : Site) (A : Psh X)

def toGamma : A.Ob →+ (A.sh S).gammaObj where
  toFun x := ⟨fun p => A.eval (S.id X) p x, A.eval_mem (S.id X) x⟩
  map_zero' := Subtype.ext (funext fun p => map_zero (A.eval (S.id X) p))
  map_add' x y := Subtype.ext (funext fun p => map_add (A.eval (S.id X) p) x y)

lemma toGamma_eval (x p) : (A.toGamma S x).1 p = A.η S p.x x :=
  rfl

variable {A} {B : Psh X}

lemma Hom.toGamma (f : A.Hom B) (x) :
    (f.sh S).gamma (A.toGamma S x) = B.toGamma S (f.atX x) :=
  Subtype.ext <| funext fun p => f.sh_eval (S.id X) p x

lemma Hom.Local.global {S : Site} {f : A.Hom B} (h : f.Local S)
    (ha : Bijective (A.toGamma S)) (hb : Injective (B.toGamma S)) : Bijective f.atX := by
  have c : Bijective (B.toGamma S ∘ f.atX) := by
    rw [show B.toGamma S ∘ f.atX = (f.sh S).gamma ∘ A.toGamma S from
      (funext (f.toGamma S)).symm]
    exact (Sh.Hom.Bijective.app (f := f.sh S) h (𝟙 X)).comp ha
  exact ⟨fun _ _ e => c.1 (congrArg (B.toGamma S) e), fun y => by
    obtain ⟨x,hx⟩ := c.2 (B.toGamma S y)
    exact ⟨x,hb hx⟩⟩

variable (A)

def classZero : A.Hom (A.one.H 0) where
  app u := AddMonoidHom.mk' (fun x => (A.one.val u).cls x rfl)
    (fun _ _ => (A.one.val u).cls_add _ _ rfl rfl)
  natural _ _ _ := rfl

lemma classZero_bijective {U} (u : U ⟶ X) : Bijective (A.classZero.app u) :=
  bijective_iff_has_inverse.mpr
    ⟨(A.one.val u).H0, fun _ => rfl, fun x => by induction x using Cx.induction; rfl⟩

def enterPresheaf : A.Hom ((A.derived S).H 0) :=
  ((A.one.unit S).H 0).comp A.classZero

lemma local_enter : (A.enterPresheaf S).Local S := by
  intro q
  have a := Coeff.Hom.local_iff S _ |>.mp (A.one.local_unit S) q 0
  have b := A.classZero.stalk_bijective S q.x (fun _ => A.classZero_bijective _)
  rw [show (A.enterPresheaf S).stalk S q.x =
      (((A.one.unit S).H 0).stalk S q.x).comp (A.classZero.stalk S q.x) from ?_]
  · exact a.comp b
  · exact AddMonoidHom.ext ((S.stalk q.x).map_comp _ _)

end Psh

variable {S : Site}

lemma Coeff.Descent.separated_zero {D : Coeff X} (h : D.Descent S) :
    Injective ((D.H 0).toGamma S) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  choose M hM using fun q : S.Pt X =>
    ((D.H 0).η_eq_zero S q.x x).mp (congrArg (fun s => s.val q) hx)
  let P : Family X := ⟨S.Pt X, fun q => (M q).U, fun q => (M q).u⟩
  have c : P.Cover S := ⟨fun q => (M q).chart, fun p x => ⟨⟨p,x⟩, _, (M ⟨p,x⟩).w⟩⟩
  have d : D.Desc P := h (𝟙 _) c
  exact d.injects (fun i j e => by omega) hM

lemma Psh.enter_bijective (A : Psh X) (h : Bijective (A.toGamma S)) :
    Bijective (A.enter S) :=
  (A.local_enter S).global h (A.one.descent_derived S).separated_zero

lemma Sh.toGamma_bijective (A : Sh S X) : Bijective (A.psh.toGamma S) := by
  have e : A.ε.gamma ∘ A.psh.toGamma S = (fun x => x) :=
    funext fun x => Subtype.ext (funext fun q => A.atPoint_eval (S.id X) q x)
  have b : Bijective A.ε.gamma := A.bijective_ε.app (𝟙 _)
  exact (b.of_comp_iff' _).mp (by rw [e]; exact bijective_id)

lemma Sh.enter_bijective (A : Sh S X) : Bijective A.enter :=
  A.psh.enter_bijective A.toGamma_bijective

lemma Sh.includeCycles_bijective (A : Sh S X) : Bijective A.includeCycles := by
  have hπ : Bijective (A.R.π 0) := by
    refine ⟨fun _ _ e => Subtype.ext (congrArg A.R.H0 e), fun x => ?_⟩
    induction x using Cx.induction; exact ⟨_,rfl⟩
  exact (hπ.of_comp_iff' _).mp A.enter_bijective

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
