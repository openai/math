module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Span.Rill
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Pour

/-!
# Amplifying comparison
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [Venue B]
variable (s : Span B) (X Y Z : B.R.Bundle)


namespace Span

abbrev C (u : s.cuts (X.tensor Y)) := s.L (X.tensor Y) Z u

def omitFirst : Adaptor (X.tensor (Y.tensor Z)) ((X.tensor Y).tensor Z) :=
  (Adaptor.assoc ..).symm

def omitSecond : Adaptor (Y.tensor (X.tensor Z)) ((X.tensor Y).tensor Z) :=
  (omitFirst Y X Z).trans ((Adaptor.braid ..).tensor (.id _))

def insertY := (s.iso (omitSecond X Y Z)).comp (s.R Y (X.tensor Z))

def insertX := (s.iso (omitFirst X Y Z)).comp (s.R X (Y.tensor Z))

omit [Venue B] in
lemma first (x y z) :
    (omitFirst X Y Z).hom.push (.tensor x (.tensor y z)) =
      .tensor (.tensor x y) z := by
  rw [← Sb.assoc_push_tensor,←Mor.seq_push]
  change ((tAssoc ..).hom ≫ₐ (tAssoc ..).inv).push _ = _
  rw [IsoA.hom_inv,Mor.aid_push]

omit [Venue B] in
lemma second (x y z) :
    (omitSecond X Y Z).hom.push (.tensor y (.tensor x z)) =
      .tensor (.tensor x y) z := by
  change ((omitFirst ..).hom ≫ₐ (tBraid ..).hom ⊗ₐ aid _).push _ = _
  rw [Mor.seq_push,first,Sb.push_tensor,Sb.braid_push_tensor,Mor.aid_push]

lemma insertY_sp (x z) :
    s.insertY X Y Z (s.sp (X.tensor Z) (.tensor x z)) =
      s.C X Y Z (s.L X Y (s.sp X x)) ⊓ s.R (X.tensor Y) Z (s.sp Z z) := by
  rw [insertY,RankHom.comp_apply,←s.spR,iso_sp,second,s.rect,s.spL]

lemma insertX_sp (y z) :
    s.insertX X Y Z (s.sp (Y.tensor Z) (.tensor y z)) =
      s.C X Y Z (s.R X Y (s.sp Y y)) ⊓ s.R (X.tensor Y) Z (s.sp Z z) := by
  rw [insertX,RankHom.comp_apply,←s.spR,iso_sp,first,s.rect,s.spR]

variable {X Y Z}
lemma pour {W : B.R.Bundle} (i : Adaptor (X.tensor Y) W) (A K : s.cuts W) {x}
    (q : X.Rational x) (k : K = s.iso i (s.L X Y (s.sp X x))) (f : A ⊔ K = ⊤)
    {t} (h : X.rank - rk x = t) :
    Pour A K ((s.iso i).comp (s.R X Y)) t where
  full := f
  width u := by
    rw [k,RankHom.comp_apply,←map_sup,iso_rk,iso_rk,←h]
    have j := rk_sup_add_rk_inf (s.R X Y u) (s.L X Y (s.sp X x))
    rw [s.measureR X Y q,RankHom.rk_apply,scale_R] at j
    linear_combination j

variable {s}

lemma pourX (Z : B.R.Bundle) {A : s.cuts (X.tensor Y)} {x} (q : X.Rational x)
    (f : A ⊔ s.L X Y (s.sp X x) = ⊤) {t} (h : X.rank - rk x = t) :

    Pour (s.C X Y Z A) (s.C X Y Z (s.L X Y (s.sp X x))) (s.insertX X Y Z) t := by
  apply s.pour (omitFirst ..) _ _ q _ _ h
  · rw [C,←s.spL,←s.spL,←s.spL,iso_sp]
    apply congrArg
    simpa only [Sb.top_tensor_top] using (first X Y Z x ⊤ ⊤).symm
  · rw [C,C,←map_sup,f,map_top]

lemma pourY (Z : B.R.Bundle) {A : s.cuts (X.tensor Y)} {y} (q : Y.Rational y)
    (f : A ⊔ s.R X Y (s.sp Y y) = ⊤) {t} (h : Y.rank - rk y = t) :
    Pour (s.C X Y Z A) (s.C X Y Z (s.R X Y (s.sp Y y))) (s.insertY X Y Z) t := by
  apply s.pour (omitSecond ..) _ _ q _ _ h
  · rw [C,←s.spR,←s.spL,←s.spL,iso_sp]
    apply congrArg
    simpa only [Sb.top_tensor_top] using (second X Y Z ⊤ y ⊤).symm
  · rw [C,C,←map_sup,f,map_top]


variable (A K : s.cuts (X.tensor Y))

abbrev Ferries (u : s.cuts (X.tensor Z)) (v : s.cuts (Y.tensor Z)) :=
  Pour.To (s.C X Y Z A) (s.C X Y Z K) (s.insertY X Y Z) (s.insertX X Y Z) u v

abbrev Returns (v : s.cuts (Y.tensor Z)) (u : s.cuts (X.tensor Z)) :=
  Pour.To (s.C X Y Z A) (s.C X Y Z K) (s.insertX X Y Z) (s.insertY X Y Z) v u

lemma amplify {u v : s.cuts (X.tensor Y)} (h : u ≤ (A ⊓ v) ⊔ K)
    {z} (q : Z.Rational z) :
    s.C X Y Z u ⊓ s.R _ Z (s.sp Z z) ≤
      s.C X Y Z A ⊓ (s.C X Y Z v ⊓ s.R _ Z (s.sp Z z)) ⊔ s.C X Y Z K := by
  apply le_trans (inf_le_inf_right _ ((s.L _ Z).monotone h))
  rw [s.distributeL _ _ q,map_inf,inf_assoc]
  exact sup_le_sup le_rfl inf_le_left

lemma ferries {x y z} (q : Z.Rational z)
    (h : s.L X Y (s.sp X x) ≤ (A ⊓ s.R X Y (s.sp Y y)) ⊔ K) :
    Ferries A K (s.sp (X.tensor Z) (.tensor x z)) (s.sp (Y.tensor Z) (.tensor y z)) := by
  rw [Ferries,Pour.To,insertY_sp,insertX_sp]
  exact amplify A K h q

lemma returns {x y z} (q : Z.Rational z)
    (h : s.R X Y (s.sp Y y) ≤ (A ⊓ s.L X Y (s.sp X x)) ⊔ K) :
    Returns A K (s.sp (Y.tensor Z) (.tensor y z)) (s.sp (X.tensor Z) (.tensor x z)) := by
  rw [Returns,Pour.To,insertX_sp,insertY_sp]
  exact amplify A K h q

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Span
