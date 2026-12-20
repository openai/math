module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.PulseBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Pulse sandwich limit

Near a stable optimizing cut, best-degree upper semicontinuity applies to all
three witnesses of the pulse. The forward inequality bounds the offset a
from above and the backward one bounds z from below, so we get both limits.

We take the joint limit with parameters near any interior point of the valid
region, not just the pointwise limit. This also works for integrals over
strikes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard
open Energy OAI.NumberTheory.HeckeWeil.AR Filter MeasureTheory
open scoped Topology

variable {B : Blocks} {v : Dims B} {b : B} {O : Orchard v} {P : O.Path}
variable {H : P.Hull} {Q : H.Prize} {D : Form v} {t l h : ℝ} {x : H.L}

structure Stable (Q : H.Prize) (D : Form v) (t : ℝ) (x : H.L) : Prop where
  regular : H.Regular x
  near (r : ℝ) : 0 < r → ∃ δ > (0:ℝ), ∀ w d, H.Limits w d →
    Q.score D t (x, H.degree x) ≤ Q.score D t (w, d) + δ →
    dist w x < r

namespace Path.Hull.Best

variable (g : H.Best)
include g

lemma score_near (Q : H.Prize) (D : Form v) (t : ℝ) (hx : H.Regular x) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ m, H.Limits y m → ∀ E ∈ Set.Icc 0 D,
      Q.score E t (y,m) ≤ Q.score E t (x,H.degree x) + ε := by
  obtain ⟨r, hr, hr'⟩ : ∃ r > (0:ℝ), r * D.dot 1 < ε/2 := by
    have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
    have ht := ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
      tendsto_id'.mpr nhdsWithin_le_nhds).mul_const (D.dot 1))
    exact (hp.and (ht.eventually (gt_mem_nhds (by simpa using half_pos he)))).exists
  have hc : Continuous (fun y => Q.pay y - t * len y) := by fun_prop
  filter_upwards [g.near hx hr, (hc.tendsto x).eventually
    (gt_mem_nhds (lt_add_of_pos_right _ (half_pos he)))] with y hm hc
  intro m hy E hE
  have h := Form.monotone_dot hE.1 (hm _ hy)
  rw [map_add, map_smul, smul_eq_mul] at h
  have h' := mul_le_mul_of_nonneg_left
    (Form.dot_le_dot hE.2 (zero_le_one' (Form v))) hr.le
  simp only [Prize.score]
  linear_combination h + h' + hr' + hc

end Path.Hull.Best

namespace Pulse

structure Stream (Q : H.Prize) (D : Form v) (l h : ℝ) (b : B) where
  p : ℝ → Pulse v b
  laws {s} : 0 < s → (p s).Laws Q D l h s
  best : H.Best
  pd : D.PD
  le : l ≤ h

namespace Stream

variable (S : Stream Q D l h b)

lemma sandwich (ht : t ∈ Set.Icc l h) (hx : Stable Q D t x) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ k, Valid D k →
      |(S.p ε).r t - len x| < δ ∧
      |(S.p ε).a k t - (quad k).dot (H.degree x)| < δ ∧
      |(S.p ε).z k t - (quad k).dot (H.degree x)| < δ := by
  obtain ⟨r, hr, hy⟩ := Metric.eventually_nhds_iff.mp
    (S.best.score_near Q (D+D) t hx.regular (half_pos (half_pos hd)))
  obtain ⟨c, hc, hstable⟩ := hx.near _ (lt_min (half_pos hr) (half_pos hd))
  have small : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < min c (min (r/2) (δ/2/2)) :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
      (lt_min hc (lt_min (half_pos hr) (half_pos (half_pos hd)))))
  filter_upwards [self_mem_nhdsWithin, small] with ε he hs
  rw [lt_min_iff, lt_min_iff] at hs
  obtain ⟨hec, her, hed⟩ := hs
  intro k hk
  have hp := S.laws he
  obtain ⟨w⟩ := hp.trident hk t ht
  have hm := S.best.limits hx.regular
  obtain ⟨hxr, hxd⟩ := lt_min_iff.mp (hstable _ _ w.lx
    ((w.flat (candidate := (x,H.degree x)) hm).trans (add_le_add le_rfl hec.le)))
  have bound (q : H.L × Form v) (hq : H.Limits q.1 q.2)
      (hdq : dist w.x.1 q.1 ≤ ε) (E) (hE : E ∈ Set.Icc 0 (D+D)) :
      Q.score E t q + ε ≤ Q.score E t (x,H.degree x) + δ/2 := by
    rw [dist_comm] at hdq
    have dn := (dist_triangle _ _ _).trans_lt
      ((add_lt_add (hdq.trans_lt her) hxr).trans_eq (add_halves r))
    have hn := hy dn q.2 hq E hE
    linear_combination hn + hed
  have low := w.lower hk hm (half_pos hd).le (bound _ w.lu w.du _
    ⟨(hk.sub_pd S.pd).nonneg, (sub_le_self _ hk.bend_nonneg).trans
      (le_add_of_nonneg_right S.pd.nonneg)⟩)
  have high := w.upper hk hm (half_pos hd).le (bound _ w.ly w.dy _
    ⟨(hk.add_pd S.pd).nonneg, add_le_add le_rfl hk.bend_le⟩)
  constructor
  · have hl := rankLen_lipschitz.dist_le_mul w.x.1 x
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at hl
    rw [abs_lt]
    constructor <;> linarith only [abs_le.mp w.rank, abs_le.mp hl, hxd, hd, hed]
  · rw [abs_lt, abs_lt]
    constructor <;> constructor <;>
      linarith only [low, high, hp.close hk t ht, hed, hd]

lemma tendsto_step : Tendsto (fun ε => (S.p ε).s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply squeeze_zero' (g := id)
  · filter_upwards [self_mem_nhdsWithin] with ε he using (S.laws he).pos.le
  · filter_upwards [self_mem_nhdsWithin] with ε he using (S.laws he).small
  · exact tendsto_id'.mpr nhdsWithin_le_nhds

lemma tendsto_rank (ht : t ∈ Set.Icc l h) (hx : Stable Q D t x) :
    Tendsto (fun ε => (S.p ε).r t) (𝓝[>] (0:ℝ)) (𝓝 (len x)) := by
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  have hk := (Valid.near S.pd b).self_of_nhds
  filter_upwards [S.sandwich ht hx hd] with ε he
  exact (he _ hk).1

/-- Joint error-and-parameter filter. -/
abbrev joint (k : Params v b) := 𝓝[>] (0:ℝ) ×ˢ 𝓝 k

lemma pos (k : Params v b) : ∀ᶠ n in joint k, 0 < n.1 :=
  tendsto_fst.eventually self_mem_nhdsWithin

variable {k : Params v b}

lemma tendsto_err (hk : ∀ᶠ y in 𝓝 k, Valid D y)
    (ht : t ∈ Set.Icc l h) (hx : Stable Q D t x) :
    Tendsto (fun n => (S.p n.1).z n.2 t - (quad n.2).dot (H.degree x)) (joint k) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  filter_upwards [tendsto_fst.eventually (S.sandwich ht hx hd), tendsto_snd.eventually hk] with n h1 h2
  rw [Real.dist_eq, sub_zero]
  exact (h1 _ h2).2.2

lemma tendsto_a (hk : ∀ᶠ y in 𝓝 k, Valid D y)
    (ht : t ∈ Set.Icc l h) (hx : Stable Q D t x) :
    Tendsto (fun n => (S.p n.1).a n.2 t) (joint k) (𝓝 ((quad k).dot (H.degree x))) := by
  have hq : Tendsto (fun n => (quad n.2).dot (H.degree x)) (joint k)
      (𝓝 ((quad k).dot (H.degree x))) :=
    Form.tendsto_dot ((continuous_quad.tendsto k).comp tendsto_snd) tendsto_const_nhds
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  filter_upwards [tendsto_fst.eventually (S.sandwich ht hx (half_pos hd)),
    tendsto_snd.eventually hk, Metric.tendsto_nhds.mp hq _ (half_pos hd)] with n h1 h2 h3
  exact (dist_triangle _ ((quad n.2).dot (H.degree x)) _).trans_lt
    ((add_lt_add (h1 _ h2).2.1 h3).trans_eq (add_halves δ))

lemma tendsto_integral (hk : ∀ᶠ y in 𝓝 k, Valid D y) (X : ℝ → H.L)
    (hx : ∀ᵐ t ∂volume, Stable Q D t (X t)) :
    Tendsto (fun n => ∫ t in l..h, (S.p n.1).a n.2 t) (joint k)
      (𝓝 (∫ t in l..h, (quad k).dot (H.degree (X t)))) := by
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => D.dot O.ceiling + (Q.size + |Q.b|) + |l| + 2 * 1) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [pos k, tendsto_snd.eventually hk] with n hn hv
    rw [Set.uIoc_of_le S.le]
    exact ((S.laws hn).integrable hv).1.aestronglyMeasurable
  · have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ≤ 1 :=
      mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)
    filter_upwards [pos k, tendsto_snd.eventually hk, tendsto_fst.eventually he] with n hn hv h1
    rw [Set.uIoc_of_le S.le]
    refine ae_of_all _ fun t ht => ?_
    rw [Real.norm_eq_abs]
    apply ((le_max_left ..).trans ((S.laws hn).bound S.best.toBasic S.pd hv ⟨ht.1.le, ht.2⟩)).trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (by norm_num))
  · rw [Set.uIoc_of_le S.le]
    exact hx.mono (fun _ hstable ht => S.tendsto_a hk ⟨ht.1.le, ht.2⟩ hstable)

end Stream
end Pulse
end OAI.NumberTheory.BSD.RADCOM.Orchard
