module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.Derived

/-! # The map from Čech total cohomology to hypercohomology -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Function

variable {S : Site} {X Y : Spc} {P : Family X}

namespace Coeff

variable (A : Coeff X)

lemma desc_derived (h : P.Cover S) : (A.derived S).Desc P :=
  A.descent_derived S (𝟙 _) h

@[no_expose]
def fromCech (h : P.Cover S) (n) : (A.cech P).total.H n →+ A.HH S n :=
  (AddEquiv.ofBijective _ (A.desc_derived h n)).symm.toAddMonoidHom.comp
    (((A.unit S).cech P).total.H n)

variable (h : P.Cover S)

lemma aug_fromCech (n x) :
    ((A.derived S).aug P).H n (A.fromCech h n x) = ((A.unit S).cech P).total.H n x :=
  (AddEquiv.ofBijective _ (A.desc_derived h n)).apply_symm_apply _

lemma fromCech_bijective (ac : ∀ i (w : P.Word (i+1)),
    ((A.unit S).app (P.base w)).QI) (n) : Bijective (A.fromCech h n) :=
  (AddEquiv.ofBijective _ (A.desc_derived h n)).symm.bijective.comp
    ((A.unit S).cech_qi P ac n)

lemma fromCech_aug (n x) :
    A.fromCech h n ((A.aug P).H n x) = A.enter S n x := by
  apply (A.desc_derived h n).1
  rw [aug_fromCech]
  exact Cx.comm_H ((A.unit S).cech_aug P) n x

variable {A} {B C : Coeff X}

lemma Hom.cech_comp (P : Family X) (g : B.Hom C) (f : A.Hom B) :
    ((g.comp f).cech P).total = (g.cech P).total.comp (f.cech P).total := rfl

lemma Hom.fromCech (f : A.Hom B) (n x) :
    f.HH S n (A.fromCech h n x) = B.fromCech h n ((f.cech P).total.H n x) := by
  apply (B.desc_derived h n).1
  change ((B.derived S).aug P).H n ((f.derived S).atX.H n _) = _
  rw [← Cx.comm_H ((f.derived S).cech_aug P), A.aug_fromCech, B.aug_fromCech,
    ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← Hom.cech_comp, derived_unit,
    Hom.cech_comp, Cx.Hom.comp_H, AddMonoidHom.comp_apply]

lemma Pair.fromCech (p : A.Pair B C) {i j k} (e : i+j=k) (x y) :
    C.fromCech h k ((p.cech P).total.H e x y) =
    p.cup S e (A.fromCech h i x) (B.fromCech h j y) := by
  apply (C.desc_derived h k).1
  rw [aug_fromCech, ((p.derived_unit S).cech P).H e]
  have q := (((p.derived S).cech_aug P).H e (A.fromCech h i x) (B.fromCech h j y)).symm
  rw [aug_fromCech, aug_fromCech] at q
  exact q

variable {Q : Family Y} {u : Y ⟶ X}

lemma Hom.refine_cech (f : A.Hom B) (g : Q.Hom P u) (n x) :
    (B.refine g).total.f n ((f.cech P).total.f n x) =
    ((f.pull u).cech Q).total.f n ((A.refine g).total.f n x) :=
  funext fun k => funext fun w => f.natural _ (g.meet w) _ (x k _)

variable (A)

lemma pull_fromCech (h' : Q.Cover S) (g : Q.Hom P u) (n x) :
    A.pullH S u n (A.fromCech h n x) =
    (A.pull u).fromCech h' n ((A.refine g).total.H n x) := by
  apply ((A.pull u).desc_derived h' n).1
  rw [aug_fromCech]
  have e := (Cx.comm_H ((A.derived S).refine_aug g) n (A.fromCech h n x)).symm
  rw [aug_fromCech, Cx.comm_H ((A.unit S).refine_cech g)] at e
  exact e

end Coeff
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
