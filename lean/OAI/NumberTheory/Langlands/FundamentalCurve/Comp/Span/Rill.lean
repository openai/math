module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Adaptor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Till
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowMixSpec
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowRectangle

/-! Window products. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [Venue B]
variable (s : Span B) (X Y Z : B.R.Bundle)


namespace Span

def L : RankHom (s.cuts X) (s.cuts (X.tensor Y)) :=
  s.place.lftHom s.a s.b X Y
def R : RankHom (s.cuts Y) (s.cuts (X.tensor Y)) :=
  s.place.rgtHom s.a s.b X Y

omit [Venue B] in
lemma scale_L : (s.L X Y).scale = Y.rank := rfl
omit [Venue B] in
lemma scale_R : (s.R X Y).scale = X.rank := rfl


lemma topsize : rk (⊤ : s.cuts X) = s.time * X.rank := by
  rw [← s.top,s.size,Sb.rk_top]; rfl

lemma spL (x) : s.sp (X.tensor Y) (.tensor x ⊤) = s.L X Y (s.sp X x) :=
  s.place.canSpec.sp_lft ..
lemma spR (y) : s.sp (X.tensor Y) (.tensor ⊤ y) = s.R X Y (s.sp Y y) :=
  s.place.canSpec.sp_rgt ..

lemma rect (x y) : s.sp (X.tensor Y) (.tensor x y) =
    s.L X Y (s.sp X x) ⊓ s.R X Y (s.sp Y y) := by
  rw [←s.spL,←s.spR]
  exact s.place.canSpec.sp_rect ..

lemma measureL {y} (h : Y.Rational y) (u) :
    rk (s.L X Y u ⊓ s.R X Y (s.sp Y y)) = rk y * rk u :=
  s.place.canSpec.rk_lft_inf_sp _ _ _ _ h u

lemma measureR {x} (h : X.Rational x) (u) :
    rk (s.R X Y u ⊓ s.L X Y (s.sp X x)) = rk x * rk u :=
  s.place.canSpec.rk_rgt_inf_sp _ _ _ _ h u


lemma distributeL {y} (h : Y.Rational y) (u v) :
    s.L X Y (u ⊔ v) ⊓ s.R X Y (s.sp Y y) =
    s.L X Y u ⊓ s.R X Y (s.sp Y y) ⊔ s.L X Y v ⊓ s.R X Y (s.sp Y y) := by
  symm
  refine eq_of_le_of_rk_ge (sup_le
    (inf_le_inf_right _ ((s.L X Y).monotone le_sup_left))
    (inf_le_inf_right _ ((s.L X Y).monotone le_sup_right))) ?_
  have m := rk_sup_add_rk_inf (s.L X Y u ⊓ s.R X Y (s.sp Y y))
    (s.L X Y v ⊓ s.R X Y (s.sp Y y))
  rw [inf_inf_inf_comm,inf_idem,←map_inf] at m
  simp only [s.measureL X Y h] at m ⊢
  linear_combination -m + rk y * rk_sup_add_rk_inf u v

lemma gapL {y} (h : Y.Rational y) (u v) :
    gap (s.L X Y u ⊓ s.R X Y (s.sp Y y)) (s.L X Y v) = rk y * gap u v := by
  rw [gap, inf_right_comm,← map_inf,s.measureL X Y h,s.measureL X Y h,gap,mul_sub]


lemma distributeR {y} (h : X.Rational y) (u v) :
    s.R X Y (u ⊔ v) ⊓ s.L X Y (s.sp X y) =
    s.R X Y u ⊓ s.L X Y (s.sp X y) ⊔ s.R X Y v ⊓ s.L X Y (s.sp X y) := by
  symm
  refine eq_of_le_of_rk_ge (sup_le
    (inf_le_inf_right _ ((s.R X Y).monotone le_sup_left))
    (inf_le_inf_right _ ((s.R X Y).monotone le_sup_right))) ?_
  have m := rk_sup_add_rk_inf (s.R X Y u ⊓ s.L X Y (s.sp X y))
    (s.R X Y v ⊓ s.L X Y (s.sp X y))
  rw [inf_inf_inf_comm,inf_idem,←map_inf] at m
  simp only [s.measureR X Y h] at m ⊢
  linear_combination -m + rk y * rk_sup_add_rk_inf u v

lemma gapR {y} (h : X.Rational y) (u v) :
    gap (s.R X Y u ⊓ s.L X Y (s.sp X y)) (s.R X Y v) = rk y * gap u v := by
  rw [gap, inf_right_comm,← map_inf,s.measureR X Y h,s.measureR X Y h,gap,mul_sub]


variable {X Y Z}

def iso (i : Adaptor X Y) : RankHom (s.cuts X) (s.cuts Y) :=
  let e := s.red.iso i.lift
  { toFun := e.sub
    map_sup' := map_sup e.sub
    map_inf' := map_inf e.sub
    map_top' := map_top e.sub
    map_bot' := map_bot e.sub
    scale := 1
    scale_nonneg := zero_le_one
    rk_apply' V := (B.R.deg_push_of_monic e.hom_monic V).trans (one_mul _).symm }

lemma iso_scale (i : Adaptor X Y) : (s.iso i).scale = 1 := rfl

lemma iso_rk (i : Adaptor X Y) (u) : rk (s.iso i u) = rk u := by
  rw [RankHom.rk_apply,iso_scale,one_mul]

lemma iso_sp (i : Adaptor X Y) (x) :
    s.iso i (s.sp X x) = s.sp Y (i.hom.push x) :=
  (i.sp s.place.canSpec ..).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Span
