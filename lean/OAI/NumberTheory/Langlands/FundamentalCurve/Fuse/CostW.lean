module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.CanvasW
public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.CostG
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCap
public import OAI.NumberTheory.Langlands.SpCylAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank

/-!
# Window premium
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}
variable {p q : Nat.Primes} {u v w : ℝ} {X Y Z : Box L}
variable {A B : Tape P L} {D E : Box L}

open Jet
variable {a b : ℝ}

local notation:max "s" => P.spec p
local notation:max "v₀" => P.place p
local notation:max "W" => P.reduce p a b
local notation:max "row" => Place.rgt (P.place p) a b
local notation:max "col" => Place.lft (P.place p) a b
local notation:max "loc" => Place.isLocal_reduce (P.place p) a b _


section

variable [(P.spec p).Good] (e : (P.place p).Eval)

private lemma quotient_gap [EvalRank] (C D : R.Bundle)
    (f : Mor C.obj D.obj) {H} (hf : Projection C D f H) (hab : a ≤ b)
    (X : Sb (W C.obj)) :
    e.gap ⊤ ((s).sp a b C H ⊔ X) =
      (b-a) * D.rank - e.len (((W).map f).push X).obj := by
  rw [sup_comm, ← hf.win_ker s, ← Mor.pull_push,
    ← e.gap_gc loc loc, Mor.push_top, (hf.win (P.place p) a b).range,
    ← e.subrank_gap loc, Subrank.gap, top_inf_eq, e.subrank_top, e.subrank_apply]
  rw [e.len_reduce, width, max_eq_left (sub_nonneg.mpr hab), D.rank_eq_rk]

private lemma chargeW [SlopeTensor R] [SpCylAPI] [EvalRank] (C S D : R.Bundle)
    (f : Mor C.obj D.obj) {H} (hf : Projection C D f H)
    {X : Sb (W C.obj)} {r : ℝ}
    (h : ∀ c, a ≤ c → c ≤ b →
      r * (b - c) ≤ e.len ((((P.place p).reduce c b).map f).push
        (((P.place p).slide a b c b C.obj).push X)).obj) :
    (scaleW e a b C S).Charge (fun U => row C S U ⊓ col C S X)
      D.rank (D.rank - r) (col C S ((s).sp a b C H)) where
  full U V le := by
    have k := (SpCylAPI.family s a b C S).left.mixed_of_ge e
      (show H ≤ ⊤ from le_top) V U
    rw [Specialization.sp_top, Place.lft_top, top_inf_eq, sup_comm, Sb.rk_top] at k
    rw [hf.rank]
    refine le_of_eq ?_
    dsimp only [scaleW]
    rw [← (e.subrank loc).gap_of_ge le, e.subrank_gap, e.subrank_gap]
    exact k.symm
  after U V le := by
    dsimp only [scaleW]
    rw [← (e.subrank loc).gap_of_ge le, e.subrank_gap, e.subrank_gap]
    apply e.window_cap
    intro c h₁ h₂
    rw [Mor.push_sup, (s).slide_suffix_push_sp h₁ h₂, quotient_gap e C D f hf h₂]
    linarith only [h c h₁ h₂]

end

lemma Pad.costs [Ambient R] [SlopeTensor R] [EvalRank] [SpCylAPI]
    (ha : Pad A) (hb : Pad B) (X u) (hv : D.mass < v) :
    Costs A B D X u v where
  generic := ha.premiumG hb X u hv
  window p e a b _ r V h := by
    have := ha.good p
    obtain ⟨f,c⟩ := ha.canvasW hb (a := a) (b := b) e D X u (D.mass_pos.trans hv).le
    refine c.premium _ (((P.place p).reduce a b).map (Fuse.q A B D X u v)).push
      (Mor.push_sup _) ?_ ((P.place p).lft a b (B.T v) (A.S X u) V) _ _ ?_
    · intro U
      dsimp only [scaleW]
      rw [← (ha.proj hb _ _ hv).win_ker (P.spec p), ← Mor.pull_bot, e.subrank_gap,
        ← e.gap_gc ((P.place p).isLocal_reduce ..) ((P.place p).isLocal_reduce ..),
        ← e.subrank_gap ((P.place p).isLocal_reduce ..), Subrank.gap,
        inf_bot_eq, e.subrank_bot, sub_zero]
    · intro z hz
      obtain ⟨lo,hi⟩ := model_support hz
      have hw : (D.shift z.1.toAdd).mass < v := by rwa [mass_shift]
      have e' : (B.S (D.shift z.1.toAdd) v).rank = m B D :=
        (hb.valid.rankS ..).trans (by rw [mass_shift])
      rw [← e']
      exact chargeW e _ _ _ _ (hb.ev_projection hw) (h _ lo hi)

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
