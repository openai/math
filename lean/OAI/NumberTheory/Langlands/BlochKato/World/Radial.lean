module

public import OAI.NumberTheory.Langlands.BlochKato.Fresh
public import OAI.NumberTheory.Langlands.BlochKato.World.Aligned
public import OAI.NumberTheory.Langlands.BlochKato.Spines.Assembly
public import OAI.NumberTheory.Langlands.Port.PortObserve

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.ReversalDegree
import OAI.NumberTheory.Langlands.ArithPortBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Period
import OAI.NumberTheory.Langlands.RawPP.Length.LengthVal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral

/-!
# RF cuts on parents

In particular radix images. Freshness by zero height; two-prime and
maximal rank give independence.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.World

open ArithmeticIntersections Packet

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C k B E r s)
open Spines

def tap (P : Pack) :
    BPort (r.bundle (W.P.t.T P.size)) (W.bank.obj (Word.leaf P.wire.tag)) :=
  W.rf P.level

def launch (P : Pack) (x : (W.P.t.T P.size).Cut) : W.mega.space.pred Mat.one :=
  W.mega.putCut P.wire.place ((W.tap P).cut (r.cut x))

def printRF (P : Pack) (x : (W.P.t.T P.size).Cut) : Cut W.mega.space :=
  Cut.copies P.keys (W.launch P x)

def bulb (p : Nat.Primes) (P : Pack) (d : ℝ) : (W.P.t.T P.size).Cut :=
  (W.P.t.radTG p (P.size - d) P.size).range

def radix (p : Nat.Primes) : Radial W.mega.space :=
  fun P d => W.printRF P (W.bulb p P d)

variable {W}
lemma Aligned.light (h : W.Aligned) (P : Pack) (f : Profile (C.G k)) :
    Spines.light W.stage.slots 0 P f = W.printRF P (W.P.label.kernel P.size f) :=
  congrArg (Cut.copies P.keys) (h.active P f).symm

open scoped Ac
namespace Aligned
variable (h : W.Aligned)
include h

lemma tape : W.P.t.Valid := h.projector.phase.tape
lemma uses (p) : p ∈ W.P.t.uses := h.projector.uses ▸ Set.mem_univ _

lemma rk_printRF (P : Pack) (x) :
    (W.printRF P x).rk = P.size - B.R.rank x.obj / W.P.t.mult := by
  have hp := h.tape.mult_pos
  have hw := P.size_pos
  let X := W.P.t.T P.size
  have hr : 0 < (r.bundle X).rank := by
    rw [r.rank_bundle,h.tape.rank hw.le]
    exact mul_pos hp hw
  rw [printRF,Cut.rk_copies,P.card_keys,launch,W.full.len_putCut,(W.tap P).rank_cut hr,
    W.full.rank_obj]
  change P.size * (1 / (r.bundle X).rank * _) = _
  rw [r.rank_bundle,h.tape.rank hw.le,r.rank_cut]
  change P.size * (_ * (X.rank - _)) = _
  rw [h.tape.rank hw.le]
  field_simp

omit h in
private lemma apart_copies {S : Space} (s : Finset Key)
    {x y : S.pred Mat.one} (e : x ⊓ y = ⊥) :
    Cut.copies s x ⊓ Cut.copies s y = ⊥ := by
  have z := S.len.sup_add_inf x y
  rw [e,S.len.bot,add_zero] at z
  refine (Cut.eq_of_le_of_rk_ge bot_le ?_).symm
  rw [Cut.rk_inf,← Cut.copies_sup,Cut.rk_copies,Cut.rk_copies,Cut.rk_copies,z,mul_add,sub_self,
    Cut.rk_bot]

omit h in
private lemma apart_printRF (P : Pack) {x y} (e : x ⊔ y = ⊤) :
    W.printRF P x ⊓ W.printRF P y = ⊥ := by
  refine apart_copies _ ?_
  rw [launch,launch,← Mega.putCut_inf,← Port.cut_inf,← Arith.Reversal.cut_sup,e]
  rw [Arith.Reversal.cut_top,Port.cut_bot,Mega.putCut_bot]

lemma rk_radix (p : Nat.Primes) (P : Pack) {d} (hd : 0 ≤ d) (hw : d ≤ P.size) :
    (W.radix p P d).rk = d := by
  have hm := h.tape.radTG_monic (h.uses p) (sub_nonneg.mpr hw) (sub_le_self _ hd)
  let X := W.bulb p P d
  have rnk : B.R.rank X.obj = (W.P.t.T (P.size-d)).rank :=
    B.R.rank_iso (X.incl_monic.iso hm X.range_incl)
  rw [radix,h.rk_printRF,rnk,h.tape.rank (sub_nonneg.mpr hw),
    mul_div_cancel_left₀ _ h.tape.mult_pos.ne',sub_sub_cancel]

private lemma fresh_bulb [Port.Observe] [E.R.Ambient]
    (p : Nat.Primes) (P : Pack) {d} (hw : d ≤ P.size) :
    W.fresh.mem (W.launch P (W.bulb p P d)) := by
  let X := W.bulb p P d
  let A := W.P.t.T P.size
  let D := W.P.t.T (P.size-d)
  let f := W.P.t.radT p (P.size-d) P.size
  have ha : A.Neutral := h.tape.neutral P.size_pos.le
  have hd : D.Neutral := h.tape.neutral (sub_nonneg.mpr hw)
  have van : A.d X = 0 := by
    have le := A.deg_le_d_fiber f.range
    rw [(hd.obj.deg_ker_range ha.obj f).2,EReal.coe_zero,D.fiber_range A f] at le
    exact le_antisymm (ha.nonpos X) le
  let Y := W.bank.obj (Word.leaf P.wire.tag)
  have hy : Y.Neutral := W.bank.neutral P.wire.tag
  have hp : 0 < Y.rank := W.bank.pos P.wire.tag
  have sl : Y.deg * (r.bundle A).rank = (r.bundle A).deg * Y.rank := by
    rw [hy.deg,r.deg_bundle,ha.deg,neg_zero,zero_mul,zero_mul]
  rw [W.fresh_mem,launch,W.full.realizes.gauge_putCut,hy.height_eq_zero_iff,
    Arith.Bundle.Clear,
    Port.Observe.d_cut_of_slope (W.tap P) sl hp,r.d_cut,van,ha.deg,EReal.coe_zero,sub_zero,mul_zero]

lemma fresh_radix [Port.Observe] [E.R.Ambient] (p : Nat.Primes) :
    Fresh W.fresh.emb (W.radix p) :=
  fun P _ _ hw =>
    ⟨Cut.copies P.keys (W.fresh.ofMem _ (h.fresh_bulb p P hw)), Cut.map_copies ..⟩

lemma independent [LengthComplete B.R.G] :
    Independent W.stage.slots 0 W.radix where
  separate {p q} ne d m hd hm := by
    obtain ⟨P, _, hw, -⟩ := wide_pair (d+m)
    refine ⟨P, by linarith, by linarith, apart_printRF P ?_⟩
    have u := h.tape.twoPrime (h.uses p) (h.uses q) ne
      (by linarith : 0 ≤ P.size-d) hd (sub_add_cancel P.size d)
    have range := u.epic.range
    rw [bip.range_desc] at range
    have inc := Mor.range_seq_le (W.P.t.radT q d (P.size - m)) (W.P.t.radT q (P.size-m) P.size)
    rw [h.tape.radT_trans (h.uses q) hd (by linarith) (sub_le_self _ hm)] at inc
    rw [bulb,bulb,Tape.radTG,Tape.radTG,
      ← Arith.Bundle.fiber_range,← Arith.Bundle.fiber_range,← Arith.Bundle.fiber_sup,
      top_unique (range.ge.trans (sup_le_sup le_rfl inc)),Arith.Bundle.fiber_top]
  active p d hd f := by
    have l := h.projector.phase.label
    obtain ⟨w,hw⟩ := Filter.eventually_atTop.1 (l.interp_eventually h.tape f)
    obtain ⟨P, _, n, -⟩ := wide_pair (d + max w 0)
    have np : d ≤ P.size := by linarith [le_max_right w 0]
    refine ⟨P, np, ?_⟩
    rw [h.light]
    exact apart_printRF P ((hw (P.size-d) (by linarith [le_max_left w 0])).sup_rad l h.tape
      (h.uses p) (sub_nonneg.mpr np) (sub_le_self _ hd))

end Aligned
end OAI.NumberTheory.Langlands.BlochKato.World
