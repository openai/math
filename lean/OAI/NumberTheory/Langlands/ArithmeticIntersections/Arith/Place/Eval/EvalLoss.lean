module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide

/-!
# Evaluated loss on specialization

The gap expected from the generic gap, minus the actual evaluated gap.
Nonnegative; averages to ordinary excess. Increases as the window
is extended from its upper endpoint down.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

open MeasureTheory
open scoped Ac

variable {R : Arith} {v : R.Place} (e : v.Eval) (s : Specialization v) (a b : ℝ)
  (A B : R.Bundle) (f : Mor A.obj B.obj)

def lossMap (X : A.Cut) (Y : B.Cut) : ℝ :=
  width a b * Langlands.gap ((A.map B f).push X) Y -
    e.gap (((v.reduce a b).map f).push (s.sp a b A X)) (s.sp a b B Y)

def lossPair (X Y : A.Cut) : ℝ :=
  width a b * Langlands.gap X Y - e.gap (s.sp a b A X) (s.sp a b A Y)

lemma lossMap_aid (X Y : A.Cut) :
    e.lossMap s a b A A (aid _) X Y = e.lossPair s a b A X Y := by
  rw [lossMap, AF.map_aid, Bundle.map_aid, Mor.aid_push, Mor.aid_push]
  rfl

lemma continuous_lossMap (X : A.Cut) (Y : B.Cut) :
    Continuous (fun e : v.Eval => e.lossMap s a b A B f X Y) :=
  continuous_const.sub (continuous_gap v ..)

variable [EvalRank] [s.Good]

lemma lossMap_eq (X : A.Cut) (Y : B.Cut) :
    e.lossMap s a b A B f X Y =
      width a b * Ranked.rk ((A.map B f).push X ⊔ Y) -
        e.len ((((v.reduce a b).map f).push (s.sp a b A X)) ⊔ s.sp a b B Y).obj := by
  rw [lossMap, Langlands.gap_eq, mul_sub, e.gap_eq (v.isLocal_reduce ..), len_sp]
  change _ - _ * Ranked.rk Y - (_ - _ * Ranked.rk Y) = _
  rw [sub_sub_sub_cancel_right]

lemma integral_lossMap (X : A.Cut) (Y : B.Cut) :
    (∫ e : v.Eval, e.lossMap s a b A B f X Y ∂v.law) = s.excessMap a b A B f X Y := by
  simp_rw [lossMap_eq]
  rw [integral_sub (integrable_const _) (v.integrable_len _),
    v.integral_len ((v.isLocal_reduce ..).of_monic (Sb.incl_monic _)), s.excessMap_eq, integral_const,
    probReal_univ, one_smul]
  rfl

lemma lossMap_eq_gap (X : A.Cut) (Y : B.Cut) :
    e.lossMap s a b A B f X Y =
      e.gap (s.sp a b B ((A.map B f).push X ⊔ Y))
        ((((v.reduce a b).map f).push (s.sp a b A X)) ⊔ s.sp a b B Y) := by
  rw [lossMap_eq, gap, len_sp, inf_eq_right.mpr
    (sup_le (s.push_sp_le _ _ _ _ _ le_sup_left) (s.sp_mono _ _ _ le_sup_right))]
  rfl

lemma lossMap_nonneg (X : A.Cut) (Y : B.Cut) : 0 ≤ e.lossMap s a b A B f X Y := by
  rw [lossMap_eq_gap]
  exact e.gap_nonneg (v.isLocal_reduce ..) ..

lemma lossPair_nonneg (X Y : A.Cut) : 0 ≤ e.lossPair s a b A X Y := by
  rw [← lossMap_aid]
  exact lossMap_nonneg ..

lemma sp_eval_gap_le (X Y : A.Cut) :
    e.gap (s.sp a b A X) (s.sp a b A Y) ≤ width a b * Langlands.gap X Y :=
  sub_nonneg.mp (e.lossPair_nonneg s a b A X Y)

lemma lossMap_sub_le (X X' : A.Cut) (Y Y' : B.Cut) :
    e.lossMap s a b A B f X Y - e.lossMap s a b A B f X' Y' ≤
      width a b * (dist X X' + dist Y Y') := by
  let g := A.map B f
  have hg : Langlands.gap (g.push X) Y - Langlands.gap (g.push X') Y' ≤ Langlands.gap X X' + Langlands.gap Y' Y := by
    linarith [Langlands.gap_triangle (g.push X) (g.push X') Y,
      Langlands.gap_triangle (g.push X') Y' Y, g.gap_push X X']
  let j := (v.reduce a b).map f
  let u := s.sp a b A
  let w := s.sp a b B
  have h := v.isLocal_reduce a b B.obj
  have hx : e.gap (j.push (u X')) (j.push (u X)) ≤ width a b * Langlands.gap X' X :=
    (e.gap_push (v.isLocal_reduce ..) h ..).trans (e.sp_eval_gap_le ..)
  have hy : e.gap (w Y) (w Y') ≤ width a b * Langlands.gap Y Y' := e.sp_eval_gap_le ..
  rw [lossMap, lossMap]
  change (width a b * Langlands.gap (g.push X) Y - e.gap (j.push (u X)) (w Y)) -
    (width a b * Langlands.gap (g.push X') Y' - e.gap (j.push (u X')) (w Y')) ≤
      width a b * (rdist X X' + rdist Y Y')
  unfold rdist
  have hw : 0 ≤ width a b := le_max_right ..
  linarith only [hx, hy, mul_le_mul_of_nonneg_left hg hw,
    e.gap_triangle h (j.push (u X')) (j.push (u X)) (w Y'),
    e.gap_triangle h (j.push (u X)) (w Y) (w Y')]

lemma lossMap_mono (X : A.Cut) (Y : B.Cut) {c : ℝ} (h : a ≤ c) :
    e.lossMap s c b A B f X Y ≤ e.lossMap s a b A B f X Y := by
  rw [lossMap_eq_gap, lossMap_eq_gap]
  have ep (D : R.Bundle) (Z : D.Cut) :
      (v.slide a b c b D.obj).push (s.sp a b D Z) = s.sp c b D Z := by
    rw [s.slide_push_sp h le_rfl, (v.slide_suffix_epic h _ _).range, inf_top_eq]
  rw [← ep B _, ← ep A _, ← ep B _, ← Mor.seq_push, ← v.slide_nat, Mor.seq_push, ← Mor.push_sup]
  exact e.gap_push (v.isLocal_reduce ..) (v.isLocal_reduce ..) ..

omit [EvalRank] [s.Good] in
lemma lossMap_le (X : A.Cut) (Y : B.Cut) :
    e.lossMap s a b A B f X Y ≤ width a b * Langlands.gap ((A.map B f).push X) Y :=
  sub_le_self _ (e.gap_nonneg (v.isLocal_reduce ..) ..)

/-- A specialization fee is submodular up to the loss. -/
lemma fee_le (X Y : A.Cut) (Z : Sb (v.reduce a b A.obj)) :
    e.gap (s.sp a b A (X ⊔ Y)) Z + e.gap (s.sp a b A (X ⊓ Y)) Z ≤
      e.gap (s.sp a b A X) Z + e.gap (s.sp a b A Y) Z + e.lossPair s a b A X Y := by
  rw [← lossMap_aid, lossMap_eq_gap, Bundle.map_aid, Mor.aid_push, AF.map_aid, Mor.aid_push]
  let U := s.sp a b A X
  let V := s.sp a b A Y
  have hl : s.sp a b A (X ⊓ Y) ≤ U ⊓ V :=
    le_inf (s.sp_mono _ _ _ inf_le_left) (s.sp_mono _ _ _ inf_le_right)
  have h := v.isLocal_reduce a b A.obj
  apply (add_le_add (e.gap_triangle h _ (U ⊔ V) _) (e.gap_mono h hl le_rfl)).trans
  rw [add_assoc, add_comm]
  apply add_le_add _ le_rfl
  have := (e.subrank h).gap_sup_inf U Z V Z
  rw [sup_idem, inf_idem] at this
  exact this

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval
