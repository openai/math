module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairingIntegrationByParts
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Vanishing planar flux test

For W smooth except finitely many punctures, tests by moving bumps.
Compare cutoff for a different kind of singularity and exact flux value in
OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Geometry.Residue, OAI.NumberTheory.Transcendence.PeriodRelations.BettiCycles.TraceBump.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LineCohomology.ParabolicPairing
open Topology Filter Complex
open scoped ContDiff ComplexConjugate

namespace EmbeddingLaw
open MeasureTheory Set
open scoped ComplexOrder
open Metric

/-- Quiet tail: modulo a potential term, little-oh of inverse distance.
For the potential, only one real component has to be small. -/
def Quiet (p : ℂ →L[ℝ] ℝ) (W : ℂ → ℂ) (c : ℂ) (l : Filter ℂ) : Prop :=
  ∃ g : ℂ → ℂ, (∀ᶠ z in l, ContDiffAt ℝ ∞ g z) ∧
    Tendsto (fun z => p (g z)) l (𝓝 0) ∧
    Tendsto (fun z => (W z - ∂ₚ g z) * (z - c)) l (𝓝 0)

def base : ContDiffBump (0 : ℂ) := ⟨1, 2, by norm_num, by norm_num⟩

def cut (c : ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  base (r⁻¹ • (z - c))

variable {p : ℂ →L[ℝ] ℝ} {W : ℂ → ℂ} {c z : ℂ} {r : ℝ}

lemma cut_nonneg : 0 ≤ cut c r := fun _ => zero_le_real.mpr base.nonneg
lemma cut_le : cut c r z ≤ 1 := by
  rw [cut, ← ofReal_one, real_le_real]
  exact base.le_one

lemma cut_one (hz : z ∈ ball c r) : cut c r =ᶠ[𝓝 z] 1 := by
  filter_upwards [isOpen_ball.mem_nhds hz] with y hy
  rw [mem_ball_iff_norm] at hy
  have hr := (norm_nonneg _).trans_lt hy
  rw [cut, base.one_of_mem_closedBall, ofReal_one, Pi.one_apply]
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
    inv_mul_le_iff₀ hr]
  simpa [base] using hy.le

lemma cut_ts (hr : 0 < r) : tsupport (cut c r) ⊆ closedBall c (r * 2) := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  by_contra hz'
  apply hz
  rw [cut, base.zero_of_le_dist, ofReal_zero]
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, le_inv_mul_iff₀ hr]
  exact le_of_not_ge (mt mem_closedBall_iff_norm.mpr hz')

lemma cut_test (hr : 0 < r) : Test (cut c r) where
  compact := (isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) (cut_ts hr)
  smooth := ofRealCLM.contDiff.comp (base.contDiff.comp
    (by fun_prop))

lemma limit {l : Filter ℂ} (hq : Quiet p W c l) (j : Filter ℝ)
    (hpos : ∀ᶠ r in j, 0 < r)
    (hmove : ∀ s ∈ l, ∀ᶠ r in j, ∀ z, r ≤ ‖z - c‖ → ‖z - c‖ ≤ r * 2 → z ∈ s) :
    Tendsto (fun r => flux p W (cut c r)) j (𝓝 0) := by
  obtain ⟨g, hs, ha, hb⟩ := hq
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let K := cost p (cut 0 1)
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ K * δ < ε := by
    have hk : 0 ≤ K := cost_nonneg p
    exact ⟨ε / (K+1), by positivity, by rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; linarith⟩
  filter_upwards [hpos, hmove _ (hs.and ((ha.eventually_mem (closedBall_mem_nhds _ hδ)).and
      (hb.eventually_mem (closedBall_mem_nhds _ hδ))))] with r hr hm
  have he : (fun z => cut c r (c + r • z)) = cut 0 1 := by
    funext
    rw [cut, add_sub_cancel_left, inv_smul_smul₀ hr.ne', cut, sub_zero, inv_one, one_smul]
  rw [rescale p (cut_test hr) c hr, he, Real.dist_eq, sub_zero]
  refine lt_of_le_of_lt (bound (g := fun z => g (c + r • z))
    p (cut_test one_pos) cut_nonneg hδ.le ?_) hδε

  intro z hz
  have hz1 : 1 ≤ ‖z‖ := by
    by_contra! h
    have hz' : z ∈ ball (0 : ℂ) 1 := by simpa using h
    exact outside true (c := 1) (cut_one hz') hz
  have hz2 : ‖z‖ ≤ 2 := by simpa using cut_ts one_pos (tsupp true hz)
  have hz' : ‖c + r • z - c‖ = r * ‖z‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hzlo : r ≤ ‖c + r • z - c‖ := by rw [hz']; exact le_mul_of_one_le_right hr.le hz1
  obtain ⟨hg, hp, hn⟩ := hm _ hzlo (by rw [hz']; gcongr)
  change ContDiffAt ℝ ∞ g _ at hg
  refine ⟨hg.comp z (by fun_prop), ?_, ?_⟩
  · simpa using hp
  · rw [dd_move false (hg.differentiableAt (by simp)), ← smul_sub, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr, mul_comm]
    apply le_trans (mul_le_mul_of_nonneg_left hzlo (norm_nonneg _))
    rw [← norm_mul]
    exact mem_closedBall_zero_iff.mp hn

private lemma small_ball {s : Set ℂ} (hs : s ∈ 𝓝 c) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ closedBall c (r * 2) ⊆ s := by
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp hs
  filter_upwards [Ioo_mem_nhdsGT (half_pos hε)] with r hr
  exact ⟨hr.1, (closedBall_subset_ball (by linarith [hr.2])).trans hs⟩

lemma limit_finite (hq : Quiet p W c (𝓝[≠] c)) :
    Tendsto (fun r => flux p W (cut c r)) (𝓝[>] 0) (𝓝 0) := by
  apply limit hq _ eventually_mem_nhdsWithin
  intro s hs
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhdsWithin_iff.mp hs
  filter_upwards [small_ball (ball_mem_nhds c hε)] with r hr z hz h
  exact hs ⟨hr.2 (mem_closedBall_iff_norm.mpr h),
    sub_ne_zero.mp (norm_pos_iff.mp (hr.1.trans_le hz))⟩

lemma limit_infty (hq : Quiet p W 0 (cocompact ℂ)) :
    Tendsto (fun r => flux p W (cut 0 r)) atTop (𝓝 0) := by
  apply limit hq _ (eventually_gt_atTop 0)
  intro s hs
  obtain ⟨t, ht, hs⟩ := mem_cocompact.mp hs
  obtain ⟨R, hR⟩ := ht.isBounded.subset_ball 0
  filter_upwards [eventually_ge_atTop R] with r hr z hz hh
  exact hs (fun h => (hr.trans hz).not_gt (mem_ball_iff_norm.mp (hR h)))

structure Plateau (s t : Set ℂ) (f : ℂ → ℂ) : Prop where
  test : Test f
  nn : 0 ≤ f
  le : ∀ z, f z ≤ 1
  onPt : ∀ z ∈ s, z ∈ t → f =ᶠ[𝓝 z] 1
  offPt : ∀ z ∈ s, z ∉ t → f =ᶠ[𝓝 z] 0

variable {s t u : Set ℂ} {f g : ℂ → ℂ}

lemma Plateau.diff (hf : Plateau s t f) (hg : Plateau s u g) (h : u ⊆ t)
    (hfg : ∀ z ∈ tsupport g, f z = 1) : Plateau s (t \ u) (fun z => f z - g z) where
  test := hf.test.sub hg.test
  nn z := sub_nonneg.mpr (by
    by_cases hz : z ∈ tsupport g
    · rw [hfg z hz]; exact hg.le _
    · rw [image_eq_zero_of_notMem_tsupport hz]; exact hf.nn z)
  le z := (sub_le_self _ (hg.nn z)).trans (hf.le z)
  onPt z hz ht := by
    simpa using! (hf.onPt z hz ht.1).sub (hg.offPt z hz ht.2)
  offPt z hz ht := by
    by_cases hu : z ∈ u
    · simpa using! (hf.onPt z hz (h hu)).sub (hg.onPt z hz hu)
    · simpa using! (hf.offPt z hz (fun hzt => ht ⟨hzt, hu⟩)).sub (hg.offPt z hz hu)

lemma Plateau.dout (hf : Plateau s t f) (hz : z ∈ tsupport (∂ₘ f)) : z ∉ s := by
  intro h
  by_cases ht : z ∈ t
  · exact outside true (c := 1) (hf.onPt z h ht) hz
  · exact outside true (c := 0) (hf.offPt z h ht) hz

lemma Plateau.out (hf : Plateau s ∅ f) (hz : z ∈ tsupport f) : z ∉ s :=
  fun h => notMem_tsupport_iff_eventuallyEq.mpr (hf.offPt z h (notMem_empty z)) hz

lemma plateau_cut (hr : 0 < r)
    (ha : ∀ z ∈ s, z ∈ t → z ∈ ball c r)
    (hb : ∀ z ∈ s, z ∉ t → z ∉ closedBall c (r * 2)) : Plateau s t (cut c r) where
  test := cut_test hr
  nn := cut_nonneg
  le _ := cut_le
  onPt z hz ht := cut_one (ha z hz ht)
  offPt z hz ht := notMem_tsupport_iff_eventuallyEq.mp (fun h => hb z hz ht (cut_ts hr h))

lemma plateau_nonpos
    (hs : s.Finite) (hw : ∀ z ∉ s, ContDiffAt ℝ ∞ W z)
    (hp : ∀ z ∉ s, 0 ≤ p (∂ₘ W z))
    (hq : ∀ c ∈ s, Quiet p W c (𝓝[≠] c))
    (ht : t ⊆ s) (hf : Plateau s t f) : flux p W f ≤ 0 := by
  induction t, hs.subset ht using Set.Finite.induction_on generalizing f with
  | empty =>
    exact (nonpos p hf.test hf.nn (fun z h => hw z (hf.out h)) (fun z h => hp z (hf.out h))).1
  | @insert c t hc _ ih =>
    have hc' := ht (mem_insert _ _)
    refine ge_of_tendsto (limit_finite (hq c hc')) ?_
    have h : (s \ {c})ᶜ ∈ 𝓝 c := hs.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [small_ball h, small_ball (hf.onPt c hc' (mem_insert _ _))] with r hr hg
    have hcut : Plateau s {c} (cut c r) :=
      plateau_cut hr.1 (by rintro z _ (rfl : z = c); exact mem_ball_self hr.1)
        (fun z hz ht hh => hr.2 hh ⟨hz, ht⟩)
    have hd := hf.diff hcut (by simp) (fun z hz => hg.2 (cut_ts hr.1 hz))
    rw [insert_sdiff_self_of_notMem hc] at hd
    rw [← sub_nonpos, ← flux_sub p hf.test hcut.test (fun z hz => hw z (hf.dout hz))
      (fun z hz => hw z (hcut.dout hz))]
    exact ih ((subset_insert ..).trans ht) hd

lemma vanishes
    (hs : s.Finite) (hw : ∀ z ∉ s, ContDiffAt ℝ ∞ W z)
    (hp : ∀ z ∉ s, 0 ≤ p (∂ₘ W z))
    (hq : ∀ c ∈ s, Quiet p W c (𝓝[≠] c))
    (hi : Quiet p W 0 (cocompact ℂ))
    (hz : z ∉ s) : p (∂ₘ W z) = 0 := by
  by_contra h
  obtain ⟨f, hf, hfz⟩ : ∃ f, Plateau s ∅ f ∧ f z = 1 := by
    have hn := hs.isClosed.isOpen_compl.mem_nhds hz
    obtain ⟨r, hr, hh⟩ := (small_ball hn).exists
    exact ⟨cut z r, plateau_cut hr (by simp) (fun x hx _ h' => hh h' hx),
      (cut_one (mem_ball_self hr)).self_of_nhds⟩
  have hneg := (nonpos p hf.test hf.nn (fun x hx => hw x (hf.out hx))
    (fun x hx => hp x (hf.out hx))).2 z hfz ((hp z hz).lt_of_ne (Ne.symm h))
  refine hneg.not_ge (le_of_tendsto (limit_infty hi) ?_)
  obtain ⟨R, hR⟩ := (hs.isCompact.union hf.test.compact).isBounded.subset_ball 0
  filter_upwards [eventually_ge_atTop R, eventually_gt_atTop 0] with r hr hr0

  have hh := hR.trans (ball_subset_ball hr)
  have hc : Plateau s s (cut 0 r) :=
    plateau_cut hr0 (fun x hx _ => hh (Or.inl hx)) (by intros; contradiction)
  have hd := hc.diff hf (empty_subset _) (fun x hx => (cut_one (hh (Or.inr hx))).self_of_nhds)
  rw [sdiff_empty] at hd
  rw [← sub_nonpos, ← flux_sub p hc.test hf.test (fun x hx => hw x (hc.dout hx))
    (fun x hx => hw x (hf.dout hx))]
  exact plateau_nonpos hs hw hp hq (.refl _) hd
