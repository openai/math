module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Eff.Fixed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.DepthAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessCompact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.DepthCost
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpTail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowMonic

/-!
# Automatic splitting: the two-excess estimate
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}
variable {p q : Nat.Primes} {u v w : ℝ} {X Y Z : Box L}
variable {t : Tape P L} (ht : t.Valid)
include ht

namespace Eff

variable (hp : p ∈ t.uses) (hy : Y ≤ X) (hz : Z ≤ X) {U} (hU : t.Fixed X w U)
include hp hy hz hU

local notation:max "I" => U ⊓ Mor.ker (t.resG X Z w)
local notation:max "V" => Mor.push (t.resG X Y w) (U ⊓ Mor.ker (t.resG X Z w))
local notation:max "g₀" => gap U (Mor.pull (t.resG X Y w) V)
local notation:max "s" => P.spec p
local notation:max "e₀" a:arg b:arg => Specialization.excessMap (P.spec p) a b
  (t.S X w) (t.S Z w) (t.res X Z w) U ⊥
local notation:max "e₁" a:arg b:arg => Specialization.excessMap (P.spec p) a b
  (t.S X w) (t.S Y w) (t.res X Y w) U V

variable {a b d : ℝ} (hw : w ≤ v)
include hw

local notation:max "M" => Mor.push (t.radSR p p X w v a b) (P.sp p a b (t.S X w) U)
local notation:max "J" => P.sp p a b (t.S X v) (Mor.push (t.radSG p X w v) I)

omit hy in
private lemma cap (hab : a ≤ b) (hl : b-a ≤ Z.lowerDepth p (v-w)) :
    gap M J ≤ e₀ a b := by
  obtain ⟨q,hq,ne⟩ := ht.exists_other p
  have := ht.places.spec hp
  have hi := inf ht hU (show t.Fixed X w (t.resG X Z w).ker from by
    simpa using res_pull ht hz (bot t Z w))
  let K := P.sp p a b (t.S X w) U ⊓ (t.resR p X Z w a b).ker
  let S := P.sp p a b (t.S X w) I
  have sk : S ≤ K := by
    refine le_inf ((s).sp_mono a b (t.S X w) inf_le_left) ?_
    have hh := (s).push_sp_le a b (t.S X w) (t.S Z w) (t.res X Z w) (X := I) (Y := ⊥)
      (by rw [Mor.push_le_iff, Mor.pull_bot]; exact inf_le_right)
    rw [Specialization.sp_bot, Mor.push_le_iff, Mor.pull_bot] at hh
    exact hh
  let r := t.radSR p q X w v a b
  have iso := ht.radSR_iso hp hq ne X hw a b
  have r_sp A : r.push (P.sp p a b (t.S X w) A) =
      P.sp p a b (t.S X v) ((t.radSG q X w v).push A) :=
    (s).push_sp_monic a b _ _ iso.monic A
  have rk' : M ≤ r.push K := by
    rw [iso.monic.push_inf, r_sp, ← hU hp hq hw]
    refine le_inf ((s).push_sp_le a b _ _ _ le_rfl) ?_
    rw [← (ht.radSR_iso hp hq ne Z hw a b).monic.ker_seq (t.resR ..),
      ← ht.radS_resR p hq hz hw, Mor.ker_seq, iso.epic.push_pull]
    rw [Mor.push_le_iff, ← Mor.ker_seq, ht.radS_resR p hp hz hw]
    have zero : t.radSR p p Z w v a b = 0 := ht.lower Z hp hw hab hl
    rw [zero, Mor.seq_zero, Mor.ker_zero]
    exact le_top
  rw [hi hp hq hw, ← r_sp]
  refine (gap_mono_left rk' _).trans ((R.gap_push r K S).trans ?_)
  rw [gap_eq, sup_eq_left.mpr sk, Specialization.excessMap, Specialization.sp_bot,
    Mor.pull_bot, Mor.pull_bot]
  dsimp only [S, PrimePlaces.sp]
  rw [Specialization.rk_sp, rk_sb, Place.len, ht.places.weight hp, one_mul, div_one]
  exact le_rfl

variable [Ambient R] [HaveTapeDepth]

lemma gap_bound (hd : Y.upperDepth p (v-w) ≤ d)
    (hb : a+d ≤ b) (hl : b-a ≤ Z.lowerDepth p (v-w)) :
    width (a+d) b * g₀ ≤ e₀ a b + e₁ (a+d) b := by
  have nd := Y.upperDepth_nonneg p (sub_nonneg.mpr hw)
  have ha : a ≤ a+d := le_add_of_nonneg_right (nd.trans hd)
  have := ht.places.spec hp
  rw [← sub_le_iff_le_add]
  refine le_trans ?_ (cap ht hp hz hU hw (ha.trans hb) hl)
  have gap' :
      width (a+d) b * g₀ - e₁ (a+d) b =
      gap ((s).sp (a+d) b (t.S X w) U)
        ((t.resR p X Y w (a+d) b).pull ((s).sp (a+d) b (t.S Y w) V)) := by
    rw [Specialization.excessMap, gap, gap, Specialization.rk_sp, Place.len,
      ht.places.weight hp, one_mul, div_one, mul_sub, rk_sb]
    exact sub_sub_sub_cancel_right ..
  let D := (s).sp a b (t.S Y v) ((t.radSG p Y w v).push V)
  have le : J ≤ (t.resR p X Y v a b).pull D := by
    rw [← Mor.push_le_iff]
    refine (s).push_sp_le a b (t.S X v) (t.S Y v) _ ?_
    change (t.resG ..).push _ ≤ _
    rw [← Mor.seq_push, ht.radS_resG hp hy hw, Mor.seq_push]
  refine le_trans ?_ (gap_anti_right le M)
  rw [gap', ← (s).slide_suffix_push_sp ha hb _ U, R.gap_gc, R.gap_gc]
  apply gap_anti_right
  rw [← Mor.seq_pull, ht.radS_resR p hp hy hw, ← Mor.seq_pull]
  unfold Tape.resR PrimePlaces.reduce
  rw [← Place.slide_nat, Mor.seq_pull, Mor.seq_pull]
  have iso := (ht.sharp Y hp hw).generic
  exact Mor.pull_mono _ ((s).pull_sp_sharp (B := t.S Y v) (nd.trans hd) rfl hb V _ iso
    ((ht.depth.capture hp Y hw).mono iso nd hd))

end Eff

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
