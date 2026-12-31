module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Delay.Generator
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Delay.Rate
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Cyl.ArrivalAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Escaping along each of the two null ends
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Delay

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.RealArith

open Kerr Optics Set Filter
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-!
## Escaping a layer by a potential

Maximize over the causal future in the layer, with an artificial
time cutoff. If the potential at an above-threshold point can always
increase in some causal tangent direction, and the unwanted boundaries
have low value, the optimum occurs on the desired exit edge. This
avoids having to integrate a chosen escaping trajectory.
-/

section

namespace Setup
open SmoothBranching.Extensions

variable {C : ℝ} {d : Backdrop} {P z v : V 4} (hd : Setup d C)
include hd

variable [Lor.PathTheory]

private lemma advance {F : V 4 → ℝ} {U : Set (V 4)}
    (hz : z ∈ screen) (hx : x z ∈ Ioo 0 wallX) (hu : U ∈ 𝓝 z)
    (cf : DifferentiableAt ℝ F z) (hv : d.cyl.lor.causal z v) (hp : 0 < fderiv ℝ F z v) :
    ∃ Q ∈ U, d.cyl.Chron z Q ∧ F z < F Q := by
  -- Pass to a strictly timelike direction.
  have can : ∃ w, d.cyl.lor.time z w ∧ 0 < fderiv ℝ F z w := by
    obtain ⟨u, h⟩ := (hd.sliced hz).good.exists_time
    obtain ⟨a, ha⟩ := exists_gt (max 0 (-(fderiv ℝ F z u) / (fderiv ℝ F z v)))
    rw [max_lt_iff, div_lt_iff₀ hp] at ha
    refine ⟨u + a • v, (hd.sliced hz).good.time_add_causal h (Cone.causal.smul hv ha.1.le), ?_⟩
    rw [map_add, map_smul, smul_eq_mul]
    rarith [ha.2]
  obtain ⟨w, hw, hpos⟩ := can
  let p (t : ℝ) := z + t • w
  have cp : ContDiff ℝ 1 p := contDiff_const.add (contDiff_id.smul contDiff_const)
  have dp (t) : HasDerivAt p w t := by
    exact (((hasDerivAt_id' t).smul_const w).const_add z).congr_deriv (one_smul ..)
  have p0 : p 0 = z := by simp only [p, zero_smul, add_zero]
  have tp := cp.continuous.tendsto 0
  rw [p0] at tp
  have ok : ∀ᶠ t in 𝓝[≥] (0:ℝ), p t ∈ screen ∧ d.cyl.lor.time (p t) w := by
    have xnear := continuous_x.continuousAt (Ioo_mem_nhds hx.1 hx.2)
    have neg : ∀ᶠ y in 𝓝 z, bil (d.cyl.g y) w w < 0 :=
      ((hd.cd hz).continuousAt.bil continuousAt_const continuousAt_const) (Iio_mem_nhds hw.1)
    refine eventually_nhdsWithin_iff.mpr ?_
    filter_upwards [tp xnear, tp.eventually neg] with t xt nt
    intro ht
    exact ⟨⟨add_nonneg hz.1 (mul_nonneg ht hw.2.le), ⟨xt.1.le, xt.2.le⟩⟩, nt, hw.2⟩
  obtain ⟨b, hb, sub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp ok
  have df : HasDerivAt (fun t => F (p t)) (fderiv ℝ F z w) 0 :=
    (show HasFDerivAt F _ (p 0) by rw [p0]; exact cf.hasFDerivAt).comp_hasDerivAt _ (dp 0)
  obtain ⟨t, hF, ht, hU⟩ := ((df.tendsto_slope_zero_right.eventually (lt_mem_nhds hpos)).and
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hb)).and
      (eventually_mem_set.mpr (tp.mono_left nhdsWithin_le_nhds hu)))).exists
  rw [zero_add, p0, smul_eq_mul] at hF
  refine ⟨p t, hU, ?_, sub_pos.mp (pos_of_mul_pos_right hF (inv_pos.mpr ht.1).le)⟩
  have sub' := (Icc_subset_Icc le_rfl ht.2.le).trans sub
  rw [← p0]
  refine Lor.Chron.of_deriv ht.1 (fun _ _ => cp.contDiffAt) (fun _ hs => (sub' hs).1) ?_
  intro s hs
  rw [(dp s).deriv]
  exact (sub' hs).2

variable [Cyl.API] {δ T : ℝ}

lemma leave (r F : V 4 → ℝ)
    (hp : P ∈ screen) (hr : r P ∈ Icc 0 δ) (ht : P 0 ≤ T)
    (cr : ∀ z ∈ screen, ContinuousAt r z) (cf : ∀ z ∈ screen, DifferentiableAt ℝ F z)
    (grow : ∀ z ∈ screen, P 0 ≤ z 0 → z 0 ≤ T → r z ∈ Ico 0 δ → F P ≤ F z →
      0 < r z ∧ x z ∈ Ioo 0 wallX ∧ z 0 < T ∧
      ∃ v, d.cyl.lor.causal z v ∧ 0 < fderiv ℝ F z v) :
    ∃ Q ∈ screen, d.cyl.Causal P Q ∧ Q 0 ≤ T ∧ r Q = δ := by
  let D := screen ∩ {z | z 0 ≤ T}
  let S := {z ∈ D ∩ r ⁻¹' Icc 0 δ | d.cyl.Causal P z}
  have k : IsCompact S := by
    have kd : IsCompact D := compact_slab T
    have kr : IsCompact (D ∩ r ⁻¹' Icc 0 δ) := by
      have cr' : ContinuousOn r D := fun _ hz => (cr _ hz.1).continuousWithinAt
      exact kd.of_isClosed_subset (cr'.preimage_isClosed_of_isClosed kd.isClosed isClosed_Icc)
        inter_subset_left
    exact kr.inter_right
      (hd.stage.isClosed_causal.preimage (continuous_const.prodMk continuous_id))
  have start : P ∈ S := ⟨⟨⟨hp, ht⟩, hr⟩, Lor.Causal.refl hp⟩
  obtain ⟨z, ⟨⟨⟨hz, hT⟩, hl, hu⟩, hc⟩, hmax⟩ :=
    k.exists_isMaxOn ⟨_, start⟩ (f := F)
      (fun _ hz => (cf _ hz.1.1.1).continuousAt.continuousWithinAt)
  rcases hu.eq_or_lt with e|hi
  · exact ⟨z, hz, hc, hT, e⟩
  obtain ⟨hr', hx, tlt, w, hw, hdiff⟩ :=
    grow _ hz (hd.stage.causal_time hc) hT ⟨hl, hi⟩ (hmax start)
  have u : r ⁻¹' Icc 0 δ ∩ {y | y 0 ≤ T} ∈ 𝓝 z := inter_mem (cr _ hz (Icc_mem_nhds hr' hi))
    ((continuous_apply 0).continuousAt (ge_mem_nhds tlt))
  obtain ⟨Q, ⟨qr, qt⟩, hq, hf⟩ := hd.advance hz hx u (cf _ hz) hw hdiff
  have mem : Q ∈ S :=
    ⟨⟨⟨hq.right_mem, qt⟩, qr⟩, hc.trans (hd.stage.causal_of_chron hq)⟩
  exact (hf.not_ge (hmax mem)).elim

end Setup
end

/-!
## Escape from the two ends of the exterior

At the horizon use the maximum-gap speed and a potential comparable
to exp(-K) gap in a thin layer. This gives a sharp launch time in terms
of K. Near infinity any finite launch time is enough.
-/

section

open Real (exp log)

structure Launch (d : Backdrop) (C δ : ℝ) : Prop extends Setup d C where
  depth : 0 < δ
  thin : δ ≤ 1/10000000
  tiny_layer : C * δ ≤ 1/100
  collar : Collar d δ

lemma Ready.launch {C : ℝ} (r : Ready C) : ∃ δ > 0, ∀ᶠ d in general, Launch d C δ := by
  have h : ∀ᶠ δ in 𝓝[>] 0, 0 < δ ∧ ∀ᶠ d in general, Launch d C δ := by
    filter_upwards [r.collar,
      Ioo_mem_nhdsGT (by rarith : (0:ℝ) < 1/10000000),
      Ioo_mem_nhdsGT (div_pos (by rarith : (0:ℝ) < 1/100) r.Cpos)] with δ hc ht hl
    refine ⟨ht.1, ?_⟩
    filter_upwards [r.setup, hc] with d hd hi
    exact ⟨hd, ht.1, ht.2.le, (le_div_iff₀' r.Cpos).mp hl.2.le, hi⟩
  exact h.exists

namespace Launch

variable {d : Backdrop} {C δ : ℝ} {P z : V 4} (hd : Launch d C δ)
include hd

lemma depth_le : δ ≤ 1/100 := by rarith [hd.thin]

lemma deep (hz : z ∈ screen) (hx : x z ≤ δ) : δ ≤ d.h.gap z := by
  rw [Height.gap]
  rarith [hx, hd.thin, (hd.h_range hz.1 (ang z)).1]

lemma away (hz : z ∈ screen) (hg : d.h.gap z ≤ δ) : δ ≤ x z := by
  rw [Height.gap] at hg
  rarith [hg, hd.thin, (hd.h_range hz.1 (ang z)).1]

/-! ### Horizon -/

private def bonus (d : Backdrop) (C : ℝ) (z : V 4) :=
  C * J d (z 0) + 20*C*d.h.gap z - d.K (z 0)

private def F (d : Backdrop) (C : ℝ) (z : V 4) :=
  exp (bonus d C z) * d.h.gap z

private lemma rise (hz : z ∈ screen) (hp : 0 < d.h.gap z) (hg : d.h.gap z ≤ δ) :
    ∃ v, d.cyl.lor.causal z v ∧ 0 < fderiv ℝ (F d C) z v := by
  let v := d.h.light d.g z
  have tube := hd.tube hz (hg.trans hd.thin)
  have s : Step d z v := ⟨hz, hd.light_causal hz tube, hd.horizon.light_time tube⟩
  let r' := fderiv ℝ d.h.gap z v
  have rate : (κ d (z 0) - C*d.m.env (z 0) - C*d.h.gap z) * d.h.gap z ≤ r' := by
    have h := (abs_le.mp (hd.horizon.gap_rate tube)).1
    rw [abs_of_pos hp] at h
    rarith [h]
  have fast : d.h.gap z / 10 ≤ r' := by
    refine le_trans ?_ rate
    rarith [(hd.κ_bounds (z 0)).1 * hp, hd.Cenv (z 0) * hp, hd.tiny_layer * hp,
      hg * hd.Cpos * hp, hp]
  have dr : HasTan z v d.h.gap r' := HasTan.of_diff ((hd.gap_cd hz).differentiableAt one_ne_zero)
  have db := ((((HasTan.const z v C).mul (s.comp (hd.dJ _))).add
    ((HasTan.const z v (20*C)).mul dr)).sub (s.comp (hd.dK _)))
  refine ⟨v, s.causal, ?_⟩
  unfold F bonus
  rw [(weighted db dr).eq]
  refine mul_pos (Real.exp_pos _) ?_
  rarith [rate, fast * hd.Cpos * hp, hd.Cpos * hp * hp]

private lemma diff (hz : z ∈ screen) : DifferentiableAt ℝ (F d C) z := by
  have dt : ContDiffAt ℝ 1 (· 0) z := contDiffAt_apply ..
  have j : ContDiffAt ℝ 1 (fun z => J d (z 0)) z := hd.cd_J.contDiffAt.comp z dt
  have k : ContDiffAt ℝ 1 (fun z => d.K (z 0)) z := hd.cd_K.contDiffAt.comp z dt
  have c : ContDiffAt ℝ 1 (bonus d C) z :=
    ((contDiffAt_const.mul j).add (contDiffAt_const.mul (hd.gap_cd hz))).sub k
  exact (c.exp.mul (hd.gap_cd hz)).differentiableAt one_ne_zero

private lemma cap (hp : P ∈ screen) (hr : 0 < d.h.gap P) (hz : z ∈ screen)
    (hf : F d C P ≤ F d C z) :
    d.K (z 0) ≤ d.K (P 0) - log (d.h.gap P) + 21*C := by
  have h : bonus d C P + log (d.h.gap P) ≤ bonus d C z := by
    rw [← Real.exp_le_exp, Real.exp_add, Real.exp_log hr]
    exact hf.trans (mul_le_of_le_one_right (Real.exp_pos _).le (hd.gap_one hz))
  unfold bonus at h
  have cp := hd.Cpos
  rarith [h, cp * hd.J0 hp.1, cp * hr, cp * hd.J1 hz.1, cp * hd.gap_one hz]

lemma from_horizon [Lor.PathTheory] [Cyl.API] {T : ℝ}
    (hp : P ∈ screen) (hr : 0 < d.h.gap P) (hx : δ ≤ x P)
    (ht : d.K (P 0) - log (d.h.gap P) + 21*C < d.K T) :
    ∃ Q ∈ screen, d.cyl.Causal P Q ∧ Q 0 ≤ T ∧ δ ≤ x Q ∧ δ ≤ d.h.gap Q := by
  have kp : d.K (P 0) < d.K T := (hd.cap hp hr hp le_rfl).trans_lt ht
  have pt := hd.mono.reflect_lt kp
  rcases le_total δ (d.h.gap P) with h|h
  · exact ⟨P, hp, Lor.Causal.refl hp, pt.le, hx, h⟩
  refine Exists.imp (fun Q hQ => ?_) (hd.leave d.h.gap (F d C) hp ⟨hr.le, h⟩ pt.le
    (fun _ hz => (hd.gap_cd hz).continuousAt) (fun _ hz => hd.diff hz) ?_)
  · obtain ⟨hq, hc, qt, eq⟩ := hQ
    exact ⟨hq, hc, qt, hd.away hq eq.le, eq.ge⟩
  intro z hz _ _ hg hf
  have pos : 0 < F d C z := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hr) hf
  have p : 0 < d.h.gap z := pos_of_mul_pos_right pos (Real.exp_pos _).le
  have X : x z < wallX := (sub_pos.mp p).trans (hd.h_range hz.1 (ang z)).2
  exact ⟨p, ⟨hd.depth.trans_le (hd.away hz hg.2.le), X⟩,
    hd.mono.reflect_lt ((hd.cap hp hr hz hf).trans_lt ht), hd.rise hz p hg.2.le⟩

/-! ### Infinity -/

private def G (d : Backdrop) (a : ℝ) (z : V 4) :=
  (1 + 2*J d (z 0)) * x z - a * z 0

private lemma G_diff (hz : z ∈ screen) (a : ℝ) : DifferentiableAt ℝ (G d a) z := by
  have dt : DifferentiableAt ℝ (· 0) z := differentiableAt_apply ..
  have j : DifferentiableAt ℝ (fun z => J d (z 0)) z :=
    (hd.dJ _).differentiableAt.comp z dt
  exact (((j.const_mul _).const_add _).mul (differentiableAt_x (xlt hz))).sub (dt.const_mul _)

private lemma half {t} (ht : 0 ≤ t) : J d t ≤ 1/2 := by
  rarith [hd.J_le ht, hd.le]

private lemma G_rise {a} (hz : z ∈ screen) (hx : x z ∈ Ioc 0 δ) (ha : a < x z^2/4) :
    ∃ v, d.cyl.lor.causal z v ∧ 0 < fderiv ℝ (G d a) z v := by
  obtain ⟨v, s, h⟩ := hd.collar _ hz hx
  have dj := (HasTan.const z v 1).add ((HasTan.const z v (2:ℝ)).mul (s.comp (hd.dJ _)))
  have dx := HasTan.of_diff (v := v) (differentiableAt_x (xlt hz))
  refine ⟨_, s.causal, ?_⟩
  unfold G
  rw [((dj.mul dx).sub ((HasTan.const z v a).mul s.tan)).eq]
  rarith [ha, h, h * hd.J0 hz.1, hd.J0 hz.1 * sq_nonneg (x z),
    hd.half hz.1 * hd.env0 (z 0) * hx.1]

lemma from_infinity [Lor.PathTheory] [Cyl.API]
    (hp : P ∈ screen) (hr : 0 < d.h.gap P) (hx : 0 < x P) :
    ∃ Q ∈ screen, d.cyl.Causal P Q ∧ δ ≤ x Q ∧ 0 < d.h.gap Q := by
  rcases le_total δ (x P) with h|h
  · exact ⟨P, hp, Lor.Causal.refl hp, h, hr⟩
  obtain ⟨a, ha, asmall⟩ := exists_between (show 0 < (x P/2)^2/4 from by positivity)
  let T := P 0 + 1/a
  have ht : P 0 ≤ T := le_add_of_nonneg_right (one_div_pos.mpr ha).le
  refine Exists.imp (fun Q hQ => ?_) (hd.leave x (G d a) hp ⟨hx.le, h⟩ ht
    (fun _ _ => continuous_x.continuousAt) (fun _ hz => hd.G_diff hz a) ?_)
  · obtain ⟨hq, hc, _, eq⟩ := hQ
    exact ⟨hq, hc, eq.ge, hd.depth.trans_le (hd.deep hq eq.le)⟩
  intro z hz hpz _ hg hf
  unfold G at hf
  have gain : x P + (z 0 - P 0)*a ≤ 2*x z := by
    rarith [hf, hd.J0 hp.1 * hx, hd.half hz.1 * hg.1]
  have lb : x P/2 ≤ x z := by rarith [gain, hpz * ha]
  have p := (half_pos hx).trans_le lb
  refine ⟨p, ⟨p, (hg.2.trans_le hd.depth_le).trans (by norm_num [wallX])⟩,
    ?_, hd.G_rise hz ⟨p, hg.2.le⟩ ?_⟩
  · have : z 0 - P 0 < 1/a := (lt_div_iff₀ ha).mpr (by rarith [gain, hx, hg.2, hd.depth_le])
    unfold T
    rarith [this]
  · rarith [asmall, pow_le_pow_left₀ (half_pos hx).le lb 2]

end Launch
end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Delay
