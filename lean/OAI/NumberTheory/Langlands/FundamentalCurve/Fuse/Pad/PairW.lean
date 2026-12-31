module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Pad.PairIdentity
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics

/-!
# Window product bound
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

omit ha hb hm hv [RectangleTheory] [CostsAPI] [Ambient R] in
private lemma monic_len {v : R.Place} (e : v.Eval)
    {X Y : R.C} (hx : v.IsLocal X) (hy : v.IsLocal Y)
    {f : Mor X Y} (hf : f.Monic) (U) :
    e.len (f.push U).obj = e.len U.obj := by
  have h := e.subrank_exchange hx hy f U ⊥
  rw [sup_bot_eq,Mor.pull_bot,hf.ker,inf_bot_eq,e.subrank_bot,e.subrank_bot,
    add_zero,add_zero] at h
  exact h

variable [KernelAPI]
include hd hu

variable (hab : a ≤ b) {r : Nat.Primes}
include hab

private lemma post_w (hw : v ≤ w) {V} (ht : WTight B A E p a b Z v V)
    (K) (hK : (win (B.ev Z w)).push K = (win (B.radS r Z v w)).push V) :
    (win (rb r X u v w)).push (yw u v p a b V) = rearW A B D X u w p a b K := by
  rw [← ha.left_w hb hd hm hu hv hab ht, ← Mor.seq_push, ((ha.mixB hb hm r u hv hw).map _).eq,
    Mor.seq_push,← Place.lftMap_reduce _ _ _ _ _ (B.S Z w),Place.lftMap_push,
    ← hK, ← Place.lftMap_push, Place.lftMap_reduce, ← Mor.seq_push, ← AF.map_seq,
    ha.ev_mix hb hm u (hv.trans_le hw)]
  rfl


lemma pairingW : WindowPairingLaws A B D E X Z u v p a b where
  left ht := ha.left_w hb hd hm hu hv hab ht
  right ht := ha.right_w hb hm hv hab ht
  bound {U V} hU hV e k hr := by
    dsimp only
    obtain ⟨r,_,ne⟩ := ha.valid.exists_other p
    obtain ⟨w,hw,hz⟩ := high v Z.mass
    have dw := hv.trans_le hw
    let K := (win (B.ev Z w)).pull ((win (B.radS r Z v w)).push V)
    have hK : (win (B.ev Z w)).push K = (win (B.radS r Z v w)).push V :=
      (((v₀).reduce_rightExact a b).map_epic (hb.ev_epic hz)).push_pull _
    have mo := (ha.win_radB hb ne.symm hab X u hv hw).monic
    rw [← monic_len e loc loc mo (wOther ..), ← monic_len e loc loc mo (_ ⊓ _),
      mo.push_inf, (ha.faceW hb hab).external ne.symm hU hv hw]
    unfold PrimePlaces.reduce
    rw [post_w ha hb hd hm hu hv hab hw hV K hK]
    have top : (b-a) * (A.S X u).rank =
        e.subrank loc (⊤ : Sb (W (A.S X u).obj)) := by
      rw [e.subrank_top, e.len_reduce, Bundle.rank_eq_rk, width, max_eq_left (by linarith)]
    rw [top]
    refine ((CostsAPI.costs ha.toReady hb.toReady X u dw).window p e hab (V := K) ?_).bound
      ((ha.faceW hb hab).exp X u dw).bot (e.subrank_bot _) ((ha.faceW hb hab).len_eval e hU dw)
    intro z hl hh c hac hcb

    have le := hm.shift_le hl hh
    unfold PrimePlaces.reduce
    rw [← hb.valid.ev_res le (Z.mass_pos.trans hz).le, AF.map_seq, Mor.seq_push, ← Mor.seq_push
      ((v₀).slide ..), ← Place.slide_nat, Mor.seq_push, hK,
      ← Mor.seq_push (win (B.radS ..)), Place.slide_nat, Mor.seq_push,
      ← Mor.seq_push, ← AF.map_seq, hb.valid.radS_res (hb.use r) le hw, AF.map_seq,
      Mor.seq_push, monic_len e ((v₀).isLocal_reduce ..) ((v₀).isLocal_reduce ..)
        (hb.slot_win ne.symm _ hw).monic]
    exact hr z hl hh c hac hcb

end Pad

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
