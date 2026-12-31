module

public import OAI.NumberTheory.Langlands.Explicit.JumpPair.Jump
public import OAI.Analysis.Langlands.FourierDefs

import OAI.Analysis.Langlands.LaplaceVerticalStrips
import OAI.Analysis.Langlands.AngularSchwartzTransform
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Recurrence by projection to compact frequency bands

Ordinary bounded functions suffice here; we apply the criterion after smoothing
the distributions.
-/

@[expose] public section
noncomputable section

open Complex Filter Set MeasureTheory
open scoped Real Topology

namespace OAI.NumberTheory.Langlands.Explicit

open Analysis.Langlands

/-- Bounded measurable function vanishing sufficiently far left. -/
structure HalfBound (F : ℝ → ℂ) : Prop where
  measurable : Measurable F
  bounded : ∃ C : ℝ, ∀ y, ‖F y‖ ≤ C
  vanishes : ∀ᶠ y in atBot, F y = 0

def damp (σ : ℝ) (F : ℝ → ℂ) (y : ℝ) : ℂ := exp (-σ * (y : ℂ)) * F y

namespace HalfBound

variable {F : ℝ → ℂ} (h : HalfBound F)
include h

lemma laplaceIntegrable {z : ℂ} (hz : z.re < 0) : LaplaceIntegrable F z := by
  obtain ⟨C,hC⟩ := h.bounded
  obtain ⟨a,ha⟩ := eventually_atBot.1 h.vanishes
  refine (((integrableOn_exp_mul_Ioi hz a).integrable_indicator
    measurableSet_Ioi).mul_const C).mono'
    ((by fun_prop : Measurable (fun y : ℝ ↦ exp (z*y))).mul h.measurable).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rcases le_or_gt y a with hy | hy
  · simp [ha _ hy, not_lt.mpr hy]
  · simpa [hy, norm_exp] using mul_le_mul_of_nonneg_left (hC y) (Real.exp_pos (z.re*y)).le

lemma integrable_damp {σ : ℝ} (hσ : 0 < σ) : Integrable (damp σ F) :=
  h.laplaceIntegrable (z := -σ) (by simpa)

lemma analyticAt_laplace {z : ℂ} (hz : z.re < 0) : AnalyticAt ℂ (laplace F) z :=
  Analysis.Langlands.analyticAt_laplace (((continuous_re.tendsto z).eventually
    (gt_mem_nhds hz)).mono (fun _ ↦ h.laplaceIntegrable))

lemma bounded_damp : ∃ C : ℝ, ∀ᶠ σ in 𝓝[>] 0, ∀ y, ‖damp σ F y‖ ≤ C := by
  obtain ⟨C,hC⟩ := h.bounded
  have : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨a,ha⟩ := eventually_atBot.1 h.vanishes
  refine ⟨Real.exp |a| * C, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with σ hσ y
  rcases le_or_gt y a with hy | hy
  · simp only [damp, ha _ hy, mul_zero, norm_zero]
    positivity
  rw [damp, norm_mul, norm_exp]
  apply mul_le_mul (Real.exp_le_exp.mpr _) (hC y) (norm_nonneg _) (Real.exp_pos _).le
  simpa using (show -σ*y ≤ |a| by nlinarith [hσ.1, hσ.2, neg_le_abs a, abs_nonneg a])

end HalfBound

/-- `F,G` both supported to the right; the wave of interest is `F(y)+G(-y)`. -/
structure BandCondition (F G : ℝ → ℂ) (r : ℂ → ℂ) : Prop where
  right : HalfBound F
  left : HalfBound G
  jump : JumpPair (fun z ↦ laplace F (-z)) (fun z ↦ - laplace G z) r

lemma angFT_swap {φ f : ℝ → ℂ} (hφ : Integrable φ) (hf : Integrable f) (x : ℝ) :
    (∫ t : ℝ, exp (I*t*x) * φ t * angFT f (-t)) =
      ∫ y, f y * angFT φ (x-y) := by
  simp only [angFT_eq_integral, smul_eq_mul, ← integral_const_mul]
  rw [integral_integral_swap]
  · congr 1
    funext y
    congr 1
    funext t
    push_cast
    rw [show I * ((x:ℂ)-y) * t = I*t*x + I * -t*y by ring, exp_add]
    ring
  · refine (hφ.norm.mul_prod hf.norm).mono' ?_ (ae_of_all _ fun ⟨t,y⟩ ↦ by simp [norm_exp])
    have h1 := hφ.aestronglyMeasurable
    have h2 := hf.aestronglyMeasurable
    refine AEStronglyMeasurable.mul (AEStronglyMeasurable.mul ?_ h1.comp_fst)
      (AEStronglyMeasurable.mul ?_ h2.comp_snd)
    all_goals apply Continuous.aestronglyMeasurable; fun_prop

namespace BandCondition

variable {F G : ℝ → ℂ} {r : ℂ → ℂ} (h : BandCondition F G r)
include h

private def both (F G : ℝ → ℂ) (σ y : ℝ) : ℂ := damp σ F y + damp σ G (-y)

private lemma integrable_both {σ : ℝ} (hσ : 0 < σ) : Integrable (both F G σ) :=
  (h.right.integrable_damp hσ).add (h.left.integrable_damp hσ).comp_neg

private lemma angFT_both {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    angFT (both F G σ) (-t) = laplace F (-(σ+I*t)) - - laplace G (-σ+I*t) := by
  unfold both
  rw [angFT_add (h.right.integrable_damp hσ) (h.left.integrable_damp hσ).comp_neg, angFT_comp_neg]
  have e (X : ℝ → ℂ) (u : ℝ) : angFT (damp σ X) u = laplace X (I*u+-σ) :=
    laplace_exp_smul _ _ _
  rw [e,e, neg_neg, ofReal_neg, sub_neg_eq_add]
  ring_nf

private lemma tendsto_both {K : ℝ → ℂ} (hK : Integrable K) :
    Tendsto (fun σ ↦ ∫ y, both F G σ y * K y) (𝓝[>] 0)
      (𝓝 (∫ y, (F y + G (-y)) * K y)) := by
  obtain ⟨A,hA⟩ := h.right.bounded_damp
  obtain ⟨B,hB⟩ := h.left.bounded_damp
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    (hK.norm.const_mul (A+B)) (ae_of_all _ fun y ↦ ?_)
  · exact eventually_mem_nhdsWithin.mono fun _ hσ ↦
      (h.integrable_both hσ).aestronglyMeasurable.mul hK.aestronglyMeasurable
  · filter_upwards [hA,hB] with σ ha hb
    refine ae_of_all _ fun y ↦ ?_
    rw [norm_mul]
    gcongr
    exact (norm_add_le _ _).trans (add_le_add (ha _) (hb _))
  · have c : Continuous fun σ ↦ both F G σ y * K y := by unfold both damp; fun_prop
    simpa [both,damp] using (c.tendsto 0).mono_left nhdsWithin_le_nhds

lemma band {φ : ℝ → ℂ} (hd : Continuous φ) (hc : HasCompactSupport φ)
    (hi : Integrable (angFT φ)) (s : Finset ℝ)
    (hs : ∀ t ∈ tsupport φ, t ∉ s → r (I*t) = 0) (x : ℝ) :
    (∫ y, (F y + G (-y)) * angFT φ (x-y)) =
      2*π * ∑ t ∈ s, exp (I*t*x) * φ t * r (I*t) := by
  have hd' : Continuous fun t : ℝ ↦ exp (I*t*x) * φ t := by fun_prop
  refine tendsto_nhds_unique (h.tendsto_both (hi.comp_sub_left x))
    ((h.jump.tendsto_integral_finset hd' hc.mul_left s
      (fun t ht ↦ hs t (tsupport_mul_subset_right ht))).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  rw [← angFT_swap (hd.integrable_of_hasCompactSupport hc) (h.integrable_both hσ)]
  simp only [h.angFT_both hσ]

lemma tendsto_band {φ : ℝ → ℂ} (hd : Continuous φ) (hc : HasCompactSupport φ)
    (hi : Integrable (angFT φ)) {u : ℕ → ℝ}
    (hu : ∀ t : ℝ, r (I*t) ≠ 0 → Tendsto (fun n ↦ exp (I*t*u n)) atTop (𝓝 1)) :
    Tendsto (fun n ↦ ∫ y, (F y + G (-y)) * angFT φ (u n-y)) atTop
      (𝓝 (∫ y, (F y + G (-y)) * angFT φ (0-y))) := by
  have fin := h.jump.finite_inter hc
  simp_rw [h.band hd hc hi fin.toFinset fun t ht hn ↦
    not_ne_iff.mp fun ne ↦ hn (fin.mem_toFinset.mpr ⟨ht,ne⟩)]
  refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun t ht ↦ ?_)
  simp only [ofReal_zero,mul_zero,exp_zero]
  exact ((hu t (fin.mem_toFinset.mp ht).2).mul_const _).mul_const _

end BandCondition

/-- Probe at scale `δ`. -/
def probe (X K : ℝ → ℂ) (δ x : ℝ) : ℂ := ∫ y, X (x-δ*y) * K y

lemma probe_angFT (X φ : ℝ → ℂ) {δ : ℝ} (hδ : δ ≠ 0) (x : ℝ) :
    probe X (angFT φ) δ x = ∫ y, X y * angFT (fun t ↦ φ (δ*t)) (x-y) := by
  simp_rw [angFT_comp_mul_left hδ, mul_smul_comm, integral_smul]
  rw [← integral_sub_left_eq_self _ _ x]
  simp only [sub_sub_cancel]
  rw [← abs_inv, ← Measure.integral_comp_mul_left]
  simp [probe, hδ]

/-- Asymptotic uniform continuity in the positive direction. -/
def TailUC (X : ℝ → ℂ) : Prop :=
  Tendsto (fun v : ℝ × ℝ ↦ X (v.1+v.2) - X v.1) (atTop ×ˢ 𝓝 0) (𝓝 0)

private lemma tendsto_probe_aux {X K : ℝ → ℂ} (hX : Continuous X)
    (hb : ∃ C : ℝ, ∀ x, ‖X x‖ ≤ C) (hi : Integrable K)
    {l : Filter ℝ} [l.IsCountablyGenerated]
    (hc : Tendsto (fun v : ℝ × ℝ ↦ X (v.1+v.2) - X v.1) (l ×ˢ 𝓝 0) (𝓝 0)) :
    Tendsto (fun v : ℝ × ℝ ↦ probe X K v.2 v.1 - X v.1 * ∫ y, K y)
      (l ×ˢ 𝓝 0) (𝓝 0) := by
  obtain ⟨C,hC⟩ := hb
  have h : Tendsto (fun v : ℝ × ℝ ↦ ∫ y, (X (v.1-v.2*y)-X v.1) * K y)
      (l ×ˢ 𝓝 0) (𝓝 (∫ _y : ℝ, (0 : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun _ ↦
        AEStronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
          hi.aestronglyMeasurable)
      (.of_forall fun v ↦ ae_of_all _ fun y ↦ ?_)
      (hi.norm.const_mul (C+C)) (ae_of_all _ fun y ↦ ?_)
    · rw [norm_mul]
      gcongr
      exact (norm_sub_le _ _).trans (add_le_add (hC _) (hC _))
    · have hs : Tendsto (fun v : ℝ × ℝ ↦ -(v.2*y)) (l ×ˢ 𝓝 0) (𝓝 0) := by
        have hs' : Tendsto Prod.snd (l ×ˢ 𝓝 (0:ℝ)) (𝓝 0) := tendsto_snd
        simpa only [zero_mul, neg_zero] using (hs'.mul_const y).neg
      simpa [Function.comp, sub_eq_add_neg] using
        (hc.comp (tendsto_fst.prodMk hs)).mul_const (K y)
  rw [integral_zero] at h
  refine h.congr fun v ↦ ?_
  unfold probe
  simp_rw [sub_mul]
  rw [integral_sub (hi.bdd_mul (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun _ ↦ hC _)) (hi.const_mul _), integral_const_mul]

lemma returns_of_probe {X K : ℝ → ℂ} (hX : Continuous X)
    (hb : ∃ C : ℝ, ∀ x, ‖X x‖ ≤ C) (hc : TailUC X)
    (hi : Integrable K) (hm : (∫ y, K y) ≠ 0)
    {u : ℕ → ℝ} (hu : Tendsto u atTop atTop)
    (h : ∀ δ : ℝ, δ ≠ 0 →
      Tendsto (fun n ↦ probe X K δ (u n)) atTop (𝓝 (probe X K δ 0))) :
    Tendsto (fun n ↦ X (u n)) atTop (𝓝 (X 0)) := by
  let c := ∫ y, K y
  suffices H : Tendsto (fun n ↦ X (u n) * c) atTop (𝓝 (X 0 * c)) by
    simpa [c,hm] using H.div_const c
  rw [Metric.tendsto_nhds]
  intro ε hε
  let P (v : ℝ × ℝ) := dist (probe X K v.2 v.1) (X v.1 * c) < ε/3
  have aux (l : Filter ℝ) [l.IsCountablyGenerated]
      (ht : Tendsto (fun v : ℝ × ℝ ↦ X (v.1+v.2) - X v.1) (l ×ˢ 𝓝 0) (𝓝 0)) :
      ∀ᶠ δ in 𝓝 (0:ℝ), ∀ᶠ x in l, P (x,δ) := by
    have hv : ∀ᶠ v in l ×ˢ 𝓝 0, P v := by
      simp only [P, dist_eq_norm]
      exact (tendsto_probe_aux hX hb hi ht).eventually (by
        simpa [Metric.ball, Filter.Eventually] using Metric.ball_mem_nhds (0:ℂ) (show 0 < ε/3 by positivity))
    obtain ⟨s,hs,t,ht,hst⟩ := mem_prod_iff.mp hv
    filter_upwards [ht] with δ hδ
    filter_upwards [hs] with x hx using hst ⟨hx,hδ⟩
  have h0 : Tendsto (fun v : ℝ × ℝ ↦ X (v.1+v.2)-X v.1) (𝓝 0 ×ˢ 𝓝 0) (𝓝 0) := by
    rw [← nhds_prod_eq]
    have ht : Continuous fun v : ℝ × ℝ ↦ X (v.1+v.2) - X v.1 := by fun_prop
    simpa using ht.tendsto (0,0)
  obtain ⟨δ,⟨hδ,hδ'⟩,hne⟩ := ((((aux _ hc).and (aux _ h0)).filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ))).and eventually_mem_nhdsWithin).exists
  filter_upwards [Metric.tendsto_nhds.mp (h δ hne) (ε/3) (by positivity),
    hu.eventually hδ] with n h1 h2
  exact (dist_triangle4 _ _ _ _).trans_lt (lt_of_lt_of_eq (add_lt_add
    (add_lt_add (by rw [dist_comm]; exact h2) h1) hδ'.self_of_nhds) (by ring))

open scoped ContDiff in
private lemma exists_probe : ∃ φ : ℝ → ℂ, Continuous φ ∧ HasCompactSupport φ ∧
    Integrable (angFT φ) ∧ (∫ y, angFT φ y) ≠ 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let φ : ℝ → ℂ := fun t ↦ b t
  have hd : ContDiff ℝ ∞ φ := ofRealCLM.contDiff.comp b.contDiff
  have hc : HasCompactSupport φ :=
    b.hasCompactSupport.comp_left (g := Complex.ofReal) ofReal_zero
  have hi : Integrable (angFT φ) := integrable_angFT_schwartz (hc.toSchwartzMap hd)
  refine ⟨_, hd.continuous,hc,hi,?_⟩
  have h0 : φ 0 = 1 := by simp [φ,b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
  have e := angFT_inversion (hd.continuous.integrable_of_hasCompactSupport hc) hi
    (hd.continuous.continuousAt (x := 0))
  simp only [neg_zero, angFT_zero, h0, real_smul, mul_one] at e
  rw [e]
  exact ofReal_ne_zero.mpr (by positivity)

lemma BandCondition.returns {F G X : ℝ → ℂ} {r : ℂ → ℂ} (h : BandCondition F G r)
    (he : ∀ y, X y = F y + G (-y)) (hd : Continuous X) (hc : TailUC X)
    {u : ℕ → ℝ} (hu : Tendsto u atTop atTop)
    (hp : ∀ t : ℝ, r (I*t) ≠ 0 → Tendsto (fun n ↦ exp (I*t*u n)) atTop (𝓝 1)) :
    Tendsto (fun n ↦ X (u n)) atTop (𝓝 (X 0)) := by
  obtain ⟨φ,hφ,hk,hi,hm⟩ := exists_probe
  have hb : ∃ C : ℝ, ∀ x, ‖X x‖ ≤ C := by
    obtain ⟨A,hA⟩ := h.right.bounded
    obtain ⟨B,hB⟩ := h.left.bounded
    exact ⟨A+B, fun y ↦ by
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add (hA _) (hB _))⟩
  refine returns_of_probe hd hb hc hi hm hu fun δ hδ ↦ ?_
  simp_rw [probe_angFT _ _ hδ, he]
  refine h.tendsto_band (φ := fun t ↦ φ (δ*t)) (by fun_prop)
    (hk.comp_homeomorph (Homeomorph.mulLeft₀ δ hδ)) ?_ hp
  rw [show angFT (fun t ↦ φ (δ*t)) = _ from funext (angFT_comp_mul_left hδ φ)]
  exact (hi.comp_div hδ).smul _

end OAI.NumberTheory.Langlands.Explicit
