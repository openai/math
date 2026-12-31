module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Span.Rill
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BrLaw

/-! Two pair windows in a triple product. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [Venue B]
variable (s : Span B) (X Y Z : B.R.Bundle)


namespace Span

open FundamentalCurve.Toric

abbrev three := X.tensor (Y.tensor Z)

def reversePair : Adaptor (three X Z Y) (three X Y Z) :=
  ((Adaptor.id X).tensor (Adaptor.braid Y Z)).symm

def backPair : Adaptor ((X.tensor Z).tensor Y) (three X Y Z) :=
  (Adaptor.assoc ..).trans (reversePair ..)

def one : RankHom (s.cuts (X.tensor Y)) (s.cuts (three X Y Z)) :=
  (s.iso (Adaptor.assoc ..)).comp (s.L _ Z)

def two : RankHom (s.cuts (X.tensor Z)) (s.cuts (three X Y Z)) :=
  (s.iso (backPair ..)).comp (s.L _ Y)

lemma ia_sp (x y z) :
    s.iso (Adaptor.assoc X Y Z) (s.sp _ (.tensor (.tensor x y) z)) =
      s.sp _ (.tensor x (.tensor y z)) := by
  rw [iso_sp]
  exact congrArg _ (Sb.assoc_push_tensor ..)

lemma ib_sp (x y z) :
    s.iso (backPair X Y Z) (s.sp _ (.tensor (.tensor x z) y)) =
      s.sp _ (.tensor x (.tensor y z)) := by
  rw [iso_sp]
  apply congrArg
  change ((tAssoc ..).hom ≫ₐ aid _ ⊗ₐ (tBraid ..).inv).push _ = _
  rw [Mor.seq_push,Sb.assoc_push_tensor,Sb.push_tensor,Mor.aid_push,
    ←Sb.braid_push_tensor y z,←Mor.seq_push,IsoA.hom_inv,Mor.aid_push]

lemma vu (u) :
    s.one X Y Z (s.sp _ u) = s.sp _ (Tri.vu _ u) := by
  rw [one,RankHom.comp_apply,←spL,iso_sp,IsoA.push_eq_pull]
  rfl

lemma vh (u) :
    s.two X Y Z (s.sp _ u) = s.sp _ (Tri.vh _ u) := by
  rw [two,RankHom.comp_apply,←spL,iso_sp,IsoA.push_eq_pull,Tri.vh,Tri.vu,←Mor.seq_pull]
  rfl

lemma one_sp (x y) :
    s.one X Y Z (s.sp _ (.tensor x y)) = s.sp _ (.tensor x (.tensor y ⊤)) := by
  rw [one,RankHom.comp_apply,←spL,ia_sp]

lemma two_sp (x z) :
    s.two X Y Z (s.sp _ (.tensor x z)) = s.sp _ (.tensor x (.tensor ⊤ z)) := by
  rw [two,RankHom.comp_apply,←spL,ib_sp]

lemma rk_one (U) (x y) {z} (q : Z.Rational z) :
    rk (s.one X Y Z U ⊓ s.sp _ (.tensor x (.tensor y z))) =
      rk z * rk (U ⊓ s.sp _ (.tensor x y)) := by
  rw [←s.ia_sp,one,RankHom.comp_apply,←map_inf,iso_rk,s.rect,←inf_assoc,←map_inf,s.measureL _ _ q]

lemma rk_two (U) (x z) {y} (q : Y.Rational y) :
    rk (s.two X Y Z U ⊓ s.sp _ (.tensor x (.tensor y z))) =
      rk y * rk (U ⊓ s.sp _ (.tensor x z)) := by
  rw [←s.ib_sp,two,RankHom.comp_apply,←map_inf,iso_rk,s.rect,←inf_assoc,←map_inf,s.measureL _ _ q]

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Span
