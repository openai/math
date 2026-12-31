module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessCompact
public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Pad.SheetMaps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeMap.TapeAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowArrow

/-!
# Efficiency on both the slot and the sheet
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}
variable {p : Nat.Primes} {u v w : ℝ} {X Y Z : Box L}
variable {A B : Tape P L} {D E : Box L}

open Jet

namespace Pad

variable [Ambient R] (ha : Pad A)
include ha
variable (hb : Pad B)
include hb
local notation:max "Sh" => sheet A B
local notation:max "Q₀" => Q A B D
local notation:max "ep" => q A B D
local notation:max "J" => wall A B D
local notation:max "r₀" => m B D

local notation:max "S" => A.S
local notation:max "T" => B.T
local notation:max "am" => A.amplify (B.T v)
local notation:max "cyl" X:arg U:arg => Sb.tensor (⊤ : Bundle.Cut (B.T v)) (U : Bundle.Cut (A.S X u))
local notation:max "hs" X:arg U:arg => wall A B D X u v ⊔
  Sb.tensor (⊤ : Bundle.Cut (B.T v)) (U : Bundle.Cut (A.S X u))
variable [TapeMap.TapeAPI] [SplitAPI]
variable (hv : D.mass < v) {U} (hU : A.Fixed X u U)
include hv hU
variable {a b : ℝ}

local notation:max "s" => P.spec p
local notation:max "v₀" => P.place p
local notation:max "W" => P.reduce p a b
local notation:max "row" => Place.rgt (P.place p) a b
local notation:max "col" => Place.lft (P.place p) a b
local notation:max "loc" => Place.isLocal_reduce (P.place p) a b _

local notation:max "N" => A.crossed p X Y u a b U
local notation:max "M" => Place.rgt (P.place p) a b (B.T v) (A.S Y u)
local notation:max "Sw" => Specialization.sp (P.spec p) a b (sheet A B Y u v)


omit hU [SplitAPI] in
lemma am_valid : (am).Valid :=
  have h := D.mass_pos.trans hv
  TapeMap.TapeAPI.valid_amplify (hb.valid.neutral h.le)
    (hb.valid.rank h.le ▸ mul_pos hb.valid.mult_pos h) ha.valid

omit [SplitAPI] [TapeMap.TapeAPI] in
lemma fixed_hs : (am).Fixed X u (hs X U) := by
  intro p q hp hq w hw
  have c := (hb.code (D.mass_pos.trans hv).le D).1
  rw [Tape.radSG_amplify,Tape.radSG_amplify,Mor.push_sup,Mor.push_sup,
    (ha.slot.radix c hp hw X).2,(ha.slot.radix c hq hw X).2,
    Sb.push_tensor,Sb.push_tensor,hU hp hq hw]

omit hU [SplitAPI] [TapeMap.TapeAPI] in
lemma res_hs (U) (hy : Y ≤ X) :
    ((am).resG X Y u).push (hs X U) = hs Y ((A.resG X Y u).push U) := by
  rw [Tape.resG_amplify,Mor.push_sup,
    ha.slot.restrict (hb.code (D.mass_pos.trans hv).le D).1 hy u,Sb.push_tensor,Mor.aid_push]

variable {j : ℤ} {z : ℝ} (hc : Cross p j X Y a b)
  (hz : 0 ≤ z) (hl : b-a ≤ Y.lowerDepth p z)
include hc hz hl


omit hv hb [TapeMap.TapeAPI] in
lemma ward_slot : rk N ≤ z * X.band.upper * rk U := by
  have := ha.good p
  have f := EfficiencyAPI.fixed ha.valid
  have e := (f.bound (ha.use p) hc hz hl).len u hU (f.bot _ _)
  have bot : A.crossed p X Y u a b ⊥ = ⊥ := by
    rw [Tape.crossed,PrimePlaces.sp,Specialization.sp_bot,Mor.push_bot]
  rw [bot, inf_bot_eq, Place.len, Place.len, ha.weight, div_one, div_one, ← rk_sb,
    ← rk_sb, rk_sb_bot, sub_zero, gap, inf_bot_eq, Sb.rk_bot, sub_zero] at e
  exact e

lemma ward_sheet :
    gap ⊤ (Sw (J Y u v) ⊔ M N) ≤
      z * X.band.upper * gap ⊤ (hs X U) + (s).excess a b (Sh X u v) (J X u v) (cyl X U) := by
  have := ha.good p
  have hm := ha.am_valid hb hv
  have f := EfficiencyAPI.fixed hm
  refine (gap_triangle _ ((am).crossed p X Y u a b (hs X U)) _).trans (add_le_add ?_ ?_)
  · have e := (f.bound (ha.use p) hc hz hl).len u (f.top _ _) (ha.fixed_hs hb hv hU)
    have top : (am).crossed p X Y u a b ⊤ = ⊤ := by
      rw [Tape.crossed,PrimePlaces.sp,Specialization.sp_top,Mor.push_top,
        (hm.cross_epi (ha.use p) hc u).range]
    rw [top, Place.len, Place.len, ha.weight, div_one, div_one] at e
    exact e

  · have coln :
        ((am).cross p X Y u a b).push ((s).sp a b (Sh X u v) (cyl X U)) = M N := by
      unfold sheet
      rw [Specialization.sp_rgt]
      exact (v₀).rgtMap_push (T v) (S X u) (S Y u) (A.cross p X Y u a b) _
    have wall := ha.wall_cross hb hc D u (D.mass_pos.trans hv).le
    unfold PrimePlaces.sp at wall
    rw [← wall, ← coln, ← Mor.push_sup,Tape.crossed]
    refine (R.gap_push _ _ _).trans ?_
    suffices ∀ (C : R.Bundle) (H K : C.Cut), gap ((s).sp a b C (H ⊔ K))
        ((s).sp a b C H ⊔ (s).sp a b C K) ≤ (s).excess a b C H K from this (Sh X u v) _ _
    intro C H K
    rw [gap_eq, sup_eq_left.mpr (sup_le ((s).sp_mono _ _ _ le_sup_left)
        ((s).sp_mono _ _ _ le_sup_right)),
      Specialization.rk_sp, Specialization.excess_eq, Place.len, ha.weight, div_one, one_mul]
    exact le_rfl

end Pad

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
