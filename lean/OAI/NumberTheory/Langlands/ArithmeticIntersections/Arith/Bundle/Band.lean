module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.BoundedSlopes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
public import OAI.NumberTheory.Langlands.Degree.HN
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree
import OAI.NumberTheory.Langlands.Degree.HNSlice

/-!
# Cutting a bounded band from a bundle

We use HN truncation to a bounded range, losing arbitrarily little rank.
The two steps (remove the high tail as subbundle, then the low tail as quotient)
are short exact and tight: profits add exactly at every argument.

Also, in a bounded-slope bundle, approximate a rational cut from below
by a bounded-slope subbundle, losing arbitrarily little rank and
no degree (`Bundle.Rational.exists_sub`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

variable {R : Arith} [Coherent R]

structure Band (A : R.Bundle) where
  high : R.Bundle
  piece : R.Bundle
  mid : R.Bundle
  low : R.Bundle
  top : Mor high.obj A.obj
  toPiece : Mor A.obj piece.obj
  fromMid : Mor mid.obj piece.obj
  bot : Mor piece.obj low.obj
  up : ShortExactA top toPiece
  down : ShortExactA fromMid bot
  up_profit (t) : A.degree.profit t = high.degree.profit t + piece.degree.profit t
  down_profit (t) : piece.degree.profit t = mid.degree.profit t + low.degree.profit t
  bounded : mid.BoundedSlopes

section
open scoped Ac

omit [Coherent R] in
private theorem rk_incl {A : R.Bundle} (X : A.Cut) (Y : Sb X.obj) :
    rk (X.incl.push Y) = rk Y :=
  (len R.G).sb_push_monic X.incl_monic Y

omit [Coherent R] in
private theorem rk_proj {A : R.Bundle} (X : A.Cut) (Y : Sb X.quot) :
    rk (X.proj.pull Y) = rk Y + rk X := by
  simpa [X.proj_epic.range] using! (len R.G).sb_pull X.proj Y

variable {A : R.Bundle} {X : A.Cut} {t : ℝ}

private theorem net_incl (h : A.Rational X) (t : ℝ) (Y : h.subbundle.Cut) :
    A.degree.net t (X.incl.push Y) = h.subbundle.degree.net t Y := by
  rw [Degree.net, degree_apply, h.d_incl_push, rk_incl]
  rfl

private theorem net_proj (h : A.Rational X) (t : ℝ) (Y : h.quotBundle.Cut) :
    A.degree.net t (X.proj.pull Y) =
      h.quotBundle.degree.net t Y + A.degree.net t X := by
  simp only [Degree.net, degree_apply, h.d_proj_pull, rk_proj, mul_add,
    sub_eq_add_neg, ← EReal.coe_neg, neg_add_rev]
  rw [EReal.coe_add]
  ac_rfl

private theorem profit_low (h : A.Rational X) (t) :
    (A.degree.low (d_ne_bot.mpr h)).profit t = h.subbundle.degree.profit t := by
  let f (Y : h.subbundle.Cut) : RankIcc (bot_le : ⊥ ≤ X) :=
    ⟨X.incl.push Y, bot_le, by simpa using X.incl.push_le_range Y⟩
  have hs : Function.Surjective f := fun Z =>
    ⟨X.incl.pull Z.val, RankIcc.ext (by simp [f, Mor.push_pull, Z.upper])⟩
  rw [← EReal.coe_eq_coe_iff, Degree.coe_profit, Degree.coe_profit, ← hs.iSup_comp]
  exact iSup_congr fun Y => (Degree.net_low ..).trans (net_incl h t Y)

private theorem profit_high (h : A.Rational X) (t) :
    (A.degree.high (d_ne_bot.mpr h)).profit t = h.quotBundle.degree.profit t := by
  let f (Y : h.quotBundle.Cut) : RankIcc (le_top : X ≤ ⊤) :=
    ⟨X.proj.pull Y, by simpa using X.proj.ker_le_pull Y, le_top⟩
  have hs : Function.Surjective f := fun Z =>
    ⟨X.proj.push Z.val, RankIcc.ext (by simp [f, Mor.pull_push, Z.lower])⟩
  rw [← EReal.coe_eq_coe_iff, Degree.coe_profit, Degree.coe_profit, ← hs.iSup_comp]
  refine iSup_congr fun Y => (Degree.net_slice ..).trans ?_
  change A.degree.net t (X.proj.pull Y) - _ = _
  rw [net_proj h t Y, ← EReal.coe_toReal (A.degree.net_ne_top t X)
    ((Degree.net_ne_bot ..).mpr (d_ne_bot.mpr h)), EReal.add_sub_cancel_right]

private theorem profit_opt (h : A.Rational X) (ho : A.degree.IsOpt t X) (r) :
    A.degree.profit r = h.subbundle.degree.profit r + h.quotBundle.degree.profit r := by
  rw [ho.tight.profit_eq r, profit_low h, profit_high h]

private def Below (A : R.Bundle) (b : ℝ) : Prop :=
  ∀ Y, A.d Y ≤ ((b * rk Y : ℝ) : EReal)

omit [Coherent R] in
private theorem below_sub (h : A.Rational X) {b} (hA : Below A b) :
    Below h.subbundle b := by
  intro Y
  simpa only [h.d_incl_push, rk_incl] using hA (X.incl.push Y)

private theorem below_quot (h : A.Rational X) (ho : A.degree.IsOpt t X) :
    Below h.quotBundle t := by
  intro Y
  have H := A.degree.net_le_profit t (X.proj.pull Y)
  rw [net_proj h, ho, ← EReal.le_sub_iff_add_le, ← EReal.coe_sub,
    sub_self, EReal.coe_zero] at H
      <;> [skip; simp; simp]
  rwa [Degree.net, degree_apply, EReal.sub_nonpos] at H

private theorem slopes_sub (h : A.Rational X) (ho : A.degree.IsOpt t X)
    {b} (hA : Below A b) : h.subbundle.SlopesIn t b where
  upper := below_sub h hA
  lower Y := by
    have H := A.degree.net_le_profit t (X.incl.push Y)
    rw [net_incl h, Degree.net, degree_apply, EReal.sub_le_iff_le_add] at H
      <;> [skip; simp; simp]
    apply H.trans
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have ed : h.subbundle.deg = A.degree.profit t + t * h.subbundle.rank :=
      EReal.coe_eq_coe_iff.mp <| h.d_eq_subbundle.symm.trans ho.degree_eq
    change _ ≤ _ - _ * (_ - rk Y)
    rw [ed]
    linarith

open Filter

private theorem high_cut (A : R.Bundle) {ε : ℝ} (hε : 0 < ε) :
    ∃ X t, A.degree.IsOpt t X ∧ rk X < ε := by
  obtain ⟨t, ht⟩ := ((continuous_rk.continuousAt.tendsto.comp
    A.degree.hn.tendsto_ge_atTop).eventually
      (gt_mem_nhds (show rk (⊥ : A.Cut) < ε by simpa))).exists
  exact ⟨_, t, A.degree.opt_hn_ge t, ht⟩

private theorem low_cut {b} (hA : Below A b) {ε : ℝ} (hε : 0 < ε) :
    ∃ X, ∃ h : A.Rational X, h.subbundle.BoundedSlopes ∧ A.deg ≤ h.subbundle.deg ∧
      h.quotBundle.rank < ε ∧
      ∀ t, A.degree.profit t = h.subbundle.degree.profit t + h.quotBundle.degree.profit t := by
  obtain ⟨s, hd, hs⟩ := (((continuous_rk.continuousAt.tendsto.comp
      A.degree.hn.tendsto_ge_atBot).eventually
        (lt_mem_nhds (sub_lt_self _ hε))).and (eventually_le_atBot 0)).exists
  let X := A.degree.hn.ge s
  have ho : A.degree.IsOpt s X := A.degree.opt_hn_ge s
  have h : A.Rational X := d_ne_bot.mp ho.ne_bot
  refine ⟨X, h, (slopes_sub h ho hA).boundedSlopes, ?_, ?_, profit_opt h ho⟩
  · have e := below_quot h ho ⊤
    rw [d_top, EReal.coe_le_coe_iff] at e
    rw [h.ses.deg]
    exact add_le_of_nonpos_right (e.trans (mul_nonpos_of_nonpos_of_nonneg hs (rk_nonneg _)))
  · change rk (⊤ : A.Cut) - ε < rk X at hd
    rw [Sb.rk_top] at hd
    change A.rank - ε < h.subbundle.rank at hd
    linarith [h.ses.rank]

theorem exists_band (A : R.Bundle) {ε : ℝ} (hε : 0 < ε) :
    ∃ band : A.Band, band.high.rank < ε ∧ band.low.rank < ε := by
  obtain ⟨X, t, ho, hr⟩ := high_cut A hε
  have h : A.Rational X := d_ne_bot.mp ho.ne_bot
  obtain ⟨Y, k, hb, -, hk, hp⟩ := low_cut (below_quot h ho) hε
  exact ⟨⟨h.subbundle, h.quotBundle, k.subbundle, k.quotBundle, _, _, _, _,
    (A.sat X).short, (h.quotBundle.sat Y).short, profit_opt h ho, hp, hb⟩, hr, hk⟩

theorem Rational.exists_sub (h : A.Rational X) {ε : ℝ} (hε : 0 < ε)
    (ha : A.BoundedSlopes) :
    ∃ B : R.Bundle, ∃ f : Mor B.obj A.obj, f.Monic ∧ B.BoundedSlopes ∧ A.d X ≤ B.deg ∧
      rk X < B.rank + ε ∧ (B.map A f).range ≤ X := by
  obtain ⟨a, b, hA⟩ := ha
  obtain ⟨Y, k, hb, hd, hr, -⟩ := low_cut (below_sub h hA.upper) hε
  refine ⟨k.subbundle, _,
    (h.subbundle.sat Y).incl_monic.seq (A.sat X).incl_monic, hb, ?_, ?_, ?_⟩
  · rwa [h.d_eq_subbundle, EReal.coe_le_coe_iff]
  · exact k.ses.rank.trans_lt (by gcongr)
  · rw [map_seq _ h.subbundle, h.subbundle_map]
    exact (Mor.range_seq_le _ _).trans (by simp)

theorem SlopesIn.sub {a b} (hA : A.SlopesIn a b) (h : A.Rational X)
    (ho : A.degree.IsOpt t X) : h.subbundle.SlopesIn t b :=
  slopes_sub h ho hA.upper

theorem SlopesIn.quot {a b} (hA : A.SlopesIn a b) (h : A.Rational X)
    (ho : A.degree.IsOpt t X) : h.quotBundle.SlopesIn a t where
  upper := below_quot h ho
  lower Y := by
    have H := hA.lower (X.proj.pull Y)
    change A.d _ ≤ ↑(_ - a * (_ - rk (X.proj.pull Y))) at H
    rw [h.d_proj_pull, h.d_eq_subbundle, rk_proj, h.ses.rank, h.ses.deg, add_comm,
      ← EReal.le_sub_iff_add_le, ← EReal.coe_sub] at H
      <;> [skip; simp; simp]
    apply H.trans
    rw [EReal.coe_le_coe_iff]
    change _ ≤ _ - _ * (_ - rk Y)
    change (_ + _ - a * (_ + _ - (rk Y + h.subbundle.rank))) - _ ≤ _
    linarith

end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
