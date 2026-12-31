module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Pad.SheetMaps
public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Premium
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowArrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowLattice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mix.SpModel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics

/-!
# Window radial isomorphisms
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

variable {a b : ℝ}

local notation:max "s" => P.spec p
local notation:max "v₀" => P.place p
local notation:max "W" => P.reduce p a b
local notation:max "row" => Place.rgt (P.place p) a b
local notation:max "col" => Place.lft (P.place p) a b
local notation:max "loc" => Place.isLocal_reduce (P.place p) a b _


omit ha hb [Ambient R] in
private lemma iso_epic (C S : R.Bundle) (he : C.rank = S.rank)
    {f : Mor (W C.obj) (W S.obj)} (hf : f.Epic) : f.IsIso := by
  refine Mor.isIso_iff.mpr ⟨Mor.monic_iff_ker.mpr ?_,hf⟩
  have k := R.deg_exact ⟨Sb.incl_monic _, f.exact_ker, hf⟩
  unfold PrimePlaces.reduce at k
  rw [Place.deg_reduce, Place.deg_reduce, ← C.rank_eq_rk, ← S.rank_eq_rk, he] at k
  symm
  apply eq_of_le_of_rk_ge bot_le
  rw [rk_sb_bot,rk_sb]
  linarith

variable {r : Nat.Primes}

lemma win_radA (ne : p ≠ r) (X) (hu : u ≤ w) (hv : D.mass < v) :
    ((W).map (radA A B D r X u w v)).IsIso := by
  refine iso_epic _ _ (by rw [ha.rank hb X u hv, ha.rank hb X w hv, ha.valid.rankS,
    ha.valid.rankS]) (Mor.Epic.of_seq (f := (W).map (ep X u v)) ?_)
  rw [← AF.map_seq, ha.q_radA hb r X hu hv, AF.map_seq]
  have i := (v₀).rgtMap_iso (B.T v) (A.S X u) (A.S X w)
    (ha.valid.radSR_iso (ha.use p) (ha.use r) ne.symm X hu a b)
  unfold Tape.radSR PrimePlaces.reduce at i
  rw [Place.rgtMap_reduce] at i
  exact i.epic.seq ((ha.proj hb X w hv).win _ _ _)

omit ha in
lemma ev_slide_radT (ne : p ≠ r) (hv : D.mass < v) (hle : v ≤ w)
    {c} (le : a ≤ c) :
    (((v₀).reduce c b).map (B.ev D w)).push
      (((v₀).slide a b c b (B.T w).obj).push ((W).map (B.radT r v w)).range) = ⊤ := by
  unfold PrimePlaces.reduce
  rw [← Mor.range_seq, Place.slide_nat, (Place.slide_suffix_epic _ le _ _).range_seq,
    ← Mor.range_seq, ← AF.map_seq,
    hb.valid.radT_ev D (hb.use r) (D.mass_pos.trans hv).le hle, AF.map_seq]
  exact (((hb.ev_projection hv).win _ _ _).seq
    (hb.valid.radSR_iso (hb.use p) (hb.use r) ne.symm D hle c b).epic).range

variable [CostsAPI]

private lemma rear_top (ne : p ≠ r) (hab : a ≤ b) (X u)
    (hv : D.mass < v) (hle : v ≤ w) :
    rearW A B D X u w p a b ((W).map (B.radT r v w)).range = ⊤ := by
  let V := ((W).map (B.radT r v w)).range
  refine Mix.eq_local loc le_top (fun e => ?_)
  have hw := hv.trans_le hle
  have k := (CostsAPI.costs ha.toReady hb.toReady X u hw).window p e hab (r := r₀) (V := V)
    (fun z _ _ c le le' => by
      have ms : (D.shift z).mass = D.mass := by simp [Box.mass]
      unfold V PrimePlaces.reduce
      rw [hb.ev_slide_radT ne (ms.trans_lt hv) hle le, ← e.subrank_apply (Place.isLocal_reduce ..),
        e.subrank_top, e.len_reduce, width, max_eq_left (sub_nonneg.mpr le'),
        ← Bundle.rank_eq_rk, hb.valid.rankS, ms, mul_comm]
      )
  rw [← e.subrank_apply loc, ← e.subrank_apply loc]
  apply le_antisymm ((e.subrank loc).mono le_top)
  refine le_trans ?_ ((k.low (by rw [WF, Place.rgt_bot, Mor.push_bot])
    (e.subrank_bot loc) ⊤).trans ((e.subrank loc).mono inf_le_right))
  rw [e.subrank_top, e.subrank_top, e.len_reduce, e.len_reduce,
    ← Bundle.rank_eq_rk, ← Bundle.rank_eq_rk, ha.rank hb X u hw, mul_left_comm]

lemma win_radB (ne : p ≠ r) (hab : a ≤ b) (X u) (hv : D.mass < v) (hle : v ≤ w) :
    ((W).map (radB A B D r X u v w)).IsIso := by
  refine iso_epic (Q₀ X u v) (Q₀ X u w)
    (by rw [ha.rank hb X u hv, ha.rank hb X u (hv.trans_le hle)]) ?_
  apply Mor.Epic.of_seq (f := (W).map (ep X u v))
  rw [← AF.map_seq, ha.q_radB hb r X u hv hle, AF.map_seq, Mor.epic_iff_range, Mor.range_seq]
  have i := (v₀).lftMap_range (B.T v) (A.S X u) (B.T w)
    (((v₀).reduce a b).map (B.radT r v w))
  rw [Place.lftMap_reduce] at i
  exact (congrArg _ i).trans (ha.rear_top hb ne hab X u hv hle)

end Pad

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
