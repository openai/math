module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.PairStep
public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Turn
public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Pad.FaceW
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowLattice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics

/-!
# Pairing identities on windows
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

local notation:max "ra" => radA A B D
local notation:max "rb" => radB A B D
local notation:max "mx" => mix A B D
local notation:max "mw" => mixWide A B D
local notation:max "S" X:arg u:arg => Bundle.obj (A.S X u)
local notation:max "T" v:arg => Bundle.obj (B.T v)
local notation:max "SZ" Z:arg v:arg => Bundle.obj (B.S Z v)

local notation:max "rp" => tr A B D E
local notation:max "ep'" => q B A E
local notation:max "Q'" => Q B A E
local notation:max "Sh'" => sheet B A
local notation:max "ra'" => radA B A E
local notation:max "rb'" => radB B A E
local notation:max "TA" u:arg => Bundle.obj (A.T u)
local notation:max "st" => strike A B D
local notation:max "st'" => strike B A E
local notation:max "rw₀" => raw A B D

variable {a b : ℝ}

local notation:max "s" => P.spec p
local notation:max "v₀" => P.place p
local notation:max "W" => P.reduce p a b
local notation:max "row" => Place.rgt (P.place p) a b
local notation:max "col" => Place.lft (P.place p) a b
local notation:max "loc" => Place.isLocal_reduce (P.place p) a b _

variable [RectangleTheory] [CostsAPI] 
variable (hd : DualLe D E) (hm : Margin X D Z) (hu : E.mass < u) (hv : D.mass < v)
include hm hv
local notation:max "win" => AF.map (Place.reduce (P.place p) a b)
local notation:max "yw" => wOther A B D E X Z
local notation:max "face₀" => WF A B D p a b X

omit hb hm hv [RectangleTheory] [CostsAPI] in
lemma slot_win {r} (ne : p ≠ r) (X) (hw : v ≤ w) : (win (A.radS r X v w)).IsIso :=
  ha.valid.radSR_iso (ha.use p) (ha.use r) ne.symm X hw a b

omit hb hm hv [RectangleTheory] [CostsAPI] in
lemma slot_rank (X u w) : (A.S X u).rank = (A.S X w).rank := by
  rw [ha.valid.rankS,ha.valid.rankS]

lemma right_w (hab : a ≤ b) {U} (ht : WTight A B D p a b X u U) :
    (win (mx X Z u v)).push (row (B.S Z v) (A.S X u) U) = face₀ u v U := by
  obtain ⟨r,_,ne⟩ := ha.valid.exists_other p
  obtain ⟨w,hw,hz⟩ := high v Z.mass
  have dw := hv.trans_le hw
  have mo : (win (rb r X u v w)).Monic := (ha.win_radB hb ne.symm hab X u hv hw).monic
  apply mo.push_injective
  rw [← Mor.seq_push,((ha.mixB hb hm r u hv hw).map _).eq,Mor.seq_push,
    rgt_move _ _ _ _ _ _ (hb.slot_win ne.symm Z hw) (hb.slot_rank Z v w),
    ← rgt_epi _ _ _ _ _ _ (hb.ev_epic hz), ← Mor.seq_push, ← AF.map_seq,
    ha.ev_mix hb hm u dw]
  exact ((ha.faceW hb hab).external ne.symm ht hv hw).symm


variable [KernelAPI]
include hd hu

lemma other_wide_w (hx : X.mass < u) (V) :
    yw u v p a b V = (win (mx X Z u v)).push (col (B.S Z v) (A.S X u) V) := by
  unfold wOther WF PrimePlaces.reduce
  rw [← Mor.seq_push,← AF.map_seq,ha.q_tr hb hd hm hu hv]
  unfold raw
  rw [AF.map_seq,Mor.seq_push,Place.braid_rgt,AF.map_seq,Mor.seq_push,
    lft_epi _ _ _ _ _ _ (ha.ev_epic hx)]

lemma left_w (hab : a ≤ b) {V} (ht : WTight B A E p a b Z v V) :
    (win (mx X Z u v)).push (col (B.S Z v) (A.S X u) V) = yw u v p a b V := by
  obtain ⟨r,_,ne⟩ := ha.valid.exists_other p
  obtain ⟨w,hw,hx⟩ := high u X.mass
  have mo : (win (ra r X u w v)).Monic := (ha.win_radA hb ne.symm X hw hv).monic
  apply mo.push_injective
  rw [← Mor.seq_push,((ha.mixA hb hm r hw hv).map _).eq,Mor.seq_push,
    lft_move _ _ _ _ _ _ (ha.slot_win ne.symm X hw) (ha.slot_rank X u w),
    ← ha.other_wide_w hb hd hm (hu.trans_le hw) hv hx]
  unfold wOther PrimePlaces.reduce
  rw [← Mor.seq_push, ((ha.trA hb hd hm hu hv r hw).map _).eq,Mor.seq_push,
    ← (hb.faceW ha hab).external ne.symm ht hu hw]

end Pad

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
