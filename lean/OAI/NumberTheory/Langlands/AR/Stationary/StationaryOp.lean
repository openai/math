module

public import OAI.NumberTheory.Langlands.AR.Opposite
public import OAI.NumberTheory.Langlands.AR.Stationary
public import OAI.NumberTheory.Langlands.WinBasic

/-! # Reversing stationarity with the arithmetic orientation -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.AR

open scoped Ac

variable {I : Type} {n : I → ℝ} {R : AR n} (S : R.Stationary)

namespace Stationary

variable (v : I) (s : ℝ) {a b a' b' : ℝ}

/-- Component to arbitrary matching endpoints. -/
def frame (X : R.C) (ha : a+s = a') (hb : b+s = b') :
    IsoA (S.shift v s (R.win v X a b)) (R.win v X a' b') := by
  subst a' b'
  exact ((S.iso v s).app X).seg a b

lemma frame_seg (X : R.C) (a b) :
    S.frame v s X (a := a) (b := b) rfl rfl = ((S.iso v s).app X).seg a b := rfl

lemma frame_change (X : R.C) (ha : a+s = a') (hb : b+s = b')
    {c d c' d' : ℝ} (hc : c+s = c') (hd : d+s = d')
    (hac : a ≤ c) (hbd : b ≤ d) :
    (R.win v X).ch a' b' c' d' ≫ₐ (S.frame v s X hc hd).inv =
      (S.frame v s X ha hb).inv ≫ₐ (S.shift v s).map ((R.win v X).ch a b c d) := by
  subst a' b' c' d'
  exact ((S.iso v s).app X).inv.seg_nat hac hbd

lemma frame_natural {X Y : R.C} (ha : a+s = a') (hb : b+s = b') (f : Mor X Y) :
    ((R.win v).map f).seg a' b' ≫ₐ (S.frame v s Y ha hb).inv =
      (S.frame v s X ha hb).inv ≫ₐ (S.shift v s).map (((R.win v).map f).seg a b) := by
  subst a' b'
  exact congrArg (fun g => Mor.seg g a b) ((S.iso v s).symm.natural f)

lemma clock_frame (X : R.C) (ha : a+s = a') (hb : b+s = b') (U : Sb (R.win v X a b)) :
    ((R.win v X).ch _ _ a' b').push ((S.clock v X).move s U) =
      (S.frame v s X ha hb).inv.pull ((S.shift v s).sub U) := by
  subst a' b'
  rw [Ac.Obj.ch_self,Mor.aid_push, ← IsoA.push_eq_pull]
  exact S.move_eq ..

lemma clock_spec (X : R.C) (ha : a+s = a') (hb : b+s = b') (U : Sb (R.gen X)) :
    ((R.win v X).ch _ _ a' b').push ((S.clock v X).move s (R.sp v U a b)) =
      R.sp v U a' b' := by
  subst a' b'
  rw [Ac.Obj.ch_self,Mor.aid_push,S.move_sp]

def mirrorFrame :
    AI ((R.op.win v).seq (Win.map (S.shift v (-s)).op)) ((R.op.win v).seq (Win.shift _ s)) where
  app X := Win.mkIso
    (fun a b => (S.frame v (-s) X.unop (neg_add b s).symm (neg_add a s).symm).symm.op)
    (fun h k => congrArg Mor.op (S.frame_change v (-s) X.unop _ _ _ _
      (neg_le_neg k) (neg_le_neg h)).symm)
  natural f := Mor.seg_ext fun _ _ =>
    congrArg Mor.op (S.frame_natural v (-s) _ _ f.unop).symm

end Stationary

open Reverse Stationary

/-- Reverse the clock together with the orientation. -/
def Stationary.op : R.op.Stationary where
  clock v X := (S.clock v X.unop).reversed
  move_sp v X U s a b := by
    apply Sb.unop_inj.mp
    refine (Win.Clock.unop_reversed_move (S.clock v X.unop) s (Reverse.sp R v U a b)).trans ?_
    refine Eq.trans ?_ (unop_sp R v U _ _).symm
    erw [unop_sp]
    exact S.clock_spec v (-s) X.unop (neg_add _ _).symm (neg_add _ _).symm U.unop
  shift v s := (S.shift v (-s)).op
  shift_exact v s := (AF.exact_op _).mpr (S.shift_exact ..)
  len_shift v s X := S.len_shift v (-s) X.unop
  iso := S.mirrorFrame
  move_eq v X s a b U := by
    apply Sb.unop_inj.mp
    have h := (AF.exact_op _).mpr (S.shift_exact v (-s))
    refine (Win.Clock.unop_reversed_move (S.clock v X.unop) s U).trans ?_
    refine (S.clock_frame v (-s) X.unop (neg_add _ _).symm (neg_add _ _).symm U.unop).trans ?_
    refine Eq.trans ?_ (Sb.unop_push ..).symm
    exact congrArg _ (h.unop_sub U).symm

lemma Stationary.op_move (v : I) (X : R.C) {a b} (U : Sb (R.op.win v X.op a b)) (s : ℝ) :
    ((S.op.clock v X.op).move s U).unop =
      ((R.win v X).ch _ _ (-(b+s)) (-(a+s))).push ((S.clock v X).move (-s) U.unop) :=
  Win.Clock.unop_reversed_move _ _ _

end OAI.NumberTheory.Langlands.AR
