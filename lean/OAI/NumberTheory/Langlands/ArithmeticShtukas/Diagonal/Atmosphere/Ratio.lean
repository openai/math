module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Weather
import OAI.NumberTheory.Langlands.Length.Defect
import OAI.NumberTheory.Langlands.Reach

/-!
# From the short-gap law to a lower bound at every width
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere

open scoped Ac

open Filter
open scoped Topology

variable {B : Cloud}

private theorem ratio_down {Y : B.N} {c d : ℝ} (p : Sb (B.W.eval d Y)) (hc : 0 < c)
    (le : c ≤ d) :
    (len B.C).sb ((B.W.down le Y).push p) / c ≤ (len B.C).sb p / d := by
  have := B.W.balanced
  have hd := hc.trans_le le
  have h := (len B.C).linear_le_h ((B.W.killed_eval d Y).sub p)
    (sub_nonneg.mpr le) (sub_le_self d hc.le)
  rw [mul_sub, div_mul_cancel₀ _ hd.ne'] at h
  rw [Wires.sb_down, Length.sb_D, div_le_iff₀ hc]
  exact sub_le_comm.mp h

variable {K : Ac.{0}} [Tensor K] {S : Store.{0}} {G H : Stock K S} {t : Tie G H}
  [Wires.ExtensionKit.{0,0}] {F : TFun K B.N} {w : Weather G H B F} {X Y : K}

/-- Projected size rate in a window. -/
private def rate (w : Weather G H B F) (p : Sb (G.F X)) (f : Mor X Y) (d : ℝ) :=
  (len B.C).sb (((F.toAF.seq (B.W.eval d)).map f).push (w.cut d p)) / d

private theorem rate_mono (hw : w.Laws t) (p : Sb (G.F X)) (f : Mor X Y)
    {c d : ℝ} (hc : 0 < c) (le : c ≤ d) : rate w p f c ≤ rate w p f d := by
  unfold rate
  change (len B.C).sb (((B.W.eval c).map (F.map f)).push (w.cut c p)) / c ≤ _
  rw [← hw.down le, ← Mor.seq_push, ← B.W.down_nat, Mor.seq_push]
  exact ratio_down _ hc le

private theorem rate_dist (w : Weather G H B F) (p q : Sb (G.F X)) (f : Mor X Y)
    {c : ℝ} (hc : 0 < c) :
    dist (rate w p f c) (rate w q f c) ≤ dist (w.cut c p) (w.cut c q) / c := by
  rw [rate, rate, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hc]
  apply div_le_div_of_nonneg_right _ hc.le
  exact (abs_rk_sub_le_rdist _ _).trans (Mor.dist_push_le ..)

variable [H.Sound]

private theorem rate_horizontal (hw : w.Laws t) (p : Sb (H.F X)) (f : Mor X Y)
    {c : ℝ} (hc : 0 < c) :
    rate w (t.inc.sb p) f c = (len H.C).sb ((H.F.map f).push p) := by
  have e := Porthole.Spec.size (w.hor hc).asSpec ((H.F.map f).push p)
  rw [Stock.Sound.unit, div_one] at e
  rw [rate, ← hw.horizontal hc, ← (w.hor hc).map_map f, ← (w.hor hc).push]
  exact e

private theorem rate_tendsto (hw : w.Laws t) (p : Sb (G.F X)) (f : Mor X Y) :
    Tendsto (rate w p f) (𝓝[>] 0)
      (𝓝 ((len H.C).sb ((H.F.map f).push (t.res.sb p)))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (hw.short p)
  filter_upwards [self_mem_nhdsWithin] with c hc
  rw [← rate_horizontal hw _ f hc]
  exact rate_dist w _ _ f hc

/-- The width-scaled projected residue length is a lower bound for
projected length at every positive width. -/
theorem projection_bound (hw : w.Laws t) (p : Sb (G.F X)) (f : Mor X Y)
    {d : ℝ} (hd : 0 < d) :
    d * (len H.C).sb ((H.F.map f).push (t.res.sb p)) ≤
      (len B.C).sb (((F.toAF.seq (B.W.eval d)).map f).push (w.cut d p)) := by
  rw [mul_comm, ← le_div_iff₀ hd]
  refine le_of_tendsto (rate_tendsto hw p f) ?_
  filter_upwards [Ioc_mem_nhdsGT hd] with c hc
  exact rate_mono hw p f hc.1 hc.2

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Atmosphere
