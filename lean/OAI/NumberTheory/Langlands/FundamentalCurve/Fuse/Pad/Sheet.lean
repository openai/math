module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Pad.SheetW
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics

/-!
# Base laws about Q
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


omit hb in
private lemma iso_gen (C S : R.Bundle) {f : Mor C.obj S.obj}
    (p : Nat.Primes) (h : ((P.reduce p 0 1).map f).IsIso) :
    (C.map S f).IsIso := by
  have := ha.good p
  refine Mor.isIso_iff.mpr ⟨Mor.monic_iff_ker.mpr ?_,Mor.epic_iff_range.mpr ?_⟩
  · have k := (P.spec p).push_sp_le 0 1 C S f (Mor.push_ker _).le
    rw [Specialization.sp_bot, Mor.push_le_iff, Mor.pull_bot, h.monic.ker,
      ← (P.spec p).sp_bot 0 1 C] at k
    symm
    apply eq_of_le_of_rk_ge bot_le
    simpa only [Specialization.rk_sp, ha.weight, width, sub_zero, max_eq_left zero_le_one,
      one_mul] using rk_mono k
  · have k := (P.spec p).push_sp_le 0 1 C S f (Mor.push_top _).le
    rw [Specialization.sp_top, Mor.push_top, h.epic.range, ← (P.spec p).sp_top 0 1 S] at k
    apply eq_of_le_of_rk_ge le_top
    simpa only [Specialization.rk_sp, ha.weight, width, sub_zero, max_eq_left zero_le_one,
      one_mul] using rk_mono k

variable [CostsAPI]

lemma sheetLaws (D) : SheetLaws A B D where
  q_epi X u _ hv := (ha.proj hb X u hv).epic
  rank i j _ := ha.rank hb i j
  deg i j _ := ha.deg hb i j
  q_res i j _ := ha.q_res hb i j
  q_cross i j _ := ha.q_cross hb i j
  q_radA p X _ _ _ := ha.q_radA hb p X
  q_radB p X u _ _ := ha.q_radB hb p X u
  radA_iso p X _ _ _ hu hv := by
    obtain ⟨r,_,ne⟩ := ha.valid.exists_other p
    exact iso_gen ha _ _ r (ha.win_radA hb ne X hu hv)
  radB_iso p X u _ _ hv h := by
    obtain ⟨r,_,ne⟩ := ha.valid.exists_other p
    exact iso_gen ha _ _ r (ha.win_radB hb ne zero_le_one X u hv h)

lemma winLaws (D) : WindowLaws A B D where
  radA_win ne _ _ _ X _ _ _ hu hv := ha.win_radA hb ne X hu hv
  radB_win ne _ _ hab X u _ _ hv hle := ha.win_radB hb ne hab X u hv hle

end Pad

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
