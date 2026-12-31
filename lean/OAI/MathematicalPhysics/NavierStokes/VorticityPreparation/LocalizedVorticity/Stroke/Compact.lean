module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Stroke.GeometryAndPressureForStroke
public import OAI.Analysis.Fourier.RectangularTorus.Periodize
public import OAI.Analysis.DifferentialForms.SolenoidalCutoff.Bog.Theory
import OAI.Analysis.VectorCalculus.Volume
import OAI.Analysis.VectorCalculus.TimeDerivative
import OAI.Analysis.VectorCalculus.Identities
import OAI.Analysis.Calculus.JetBounds.Integral
import OAI.Analysis.HeatKernel.Action

/-!
# Impulses for clipped packets

For the pressure argument, work with localized sources. Clip
(solenoidally) in labels near each packet's seat; this costs almost
nothing if the incoming tails are very small. Then obtain:

* a compact impulse, controlled to logarithmic losses in a very
  crude differentiability scale;
* for more regular packets in a heating stroke, an impulse also
  benefiting from a gauge gain (trading away some localization).
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.DifferentialForms.SolenoidalCutoff OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.HeatKernel OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Metric _root_.MeasureTheory
open scoped ContDiff
namespace VorticityPreparation.LocalizedVorticity.Stroke
open scoped FastVector StrokePay Still

/-! ## Localization -/

variable {p : Cell} {z : R3} {r R : ℝ} {f : VF} {A : Set R3}

def Local (p : Cell) (z : R3) (r : ℝ) (f : VF) : Prop :=
  ∀ x, f x ≠ 0 → perDist p.L z x ≤ r

lemma Local.weaken (h : Local p z r f) (le : r ≤ R) :
    Local p z R f :=
  fun x hx => (h x hx).trans le

lemma Local.ts (h : Local p z r f) : tsupport f ⊆ {x | perDist p.L z x ≤ r} :=
  closure_minimal h (isClosed_le (continuous_perDist ..) continuous_const)

lemma Local.periodize {f : VF} (h : f.support ⊆ closedBall z r) :
    Local p z r (Analysis.Fourier.RectangularTorus.periodize p.L f) := by
  intro x hx
  rw [perDist_comm]
  by_contra! bad
  apply hx
  unfold Analysis.Fourier.RectangularTorus.periodize
  exact (tsum_congr fun k => show f (x + perShift p.L k) = 0 from by_contra fun nk =>
    bad.not_ge ((perDist_le_shift _ _ _ k).trans (h nk))).trans tsum_zero

def lineRad (p : Cell) : ℝ := p.h * p.E ^ (13.5 : ℝ)
def clipRad (p : Cell) : ℝ := p.h * p.E ^ (0.00021 : ℝ)

namespace Still
attribute [scoped trop_rule] lineRad.eq_def clipRad.eq_def
end Still

section
variable [StrokeCash p]

lemma Local.region (h : Local p z (lineRad p) f) (hz : p.SeatedIn A z) :
    tsupport f ⊆ Stroke.region p A := by
  intro x hx
  obtain ⟨k, -, d⟩ := exists_perDist_rep (by pay : 0 < p.L) z x
  exact ⟨k, hz.buffer (d.trans_le ((h.ts hx).trans (by pay)))⟩

lemma ball_in (hz : p.SeatedIn A z) :
    closedBall z (lineRad p) ⊆ closedBall 0 (p.L / 4) :=
  closedBall_subset_closedBall' (by rw [dist_zero_right]; pay [hz.loc])

lemma Local.integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Local p z p.tailRad f) (hz : p.SeatedIn A z)
    {g : R3 → E} (hg : ∀ x, f x = 0 → g x = 0)
    {M : ℝ} (hb : ∀ x ∈ closedBall z p.tailRad, ‖g x‖ ≤ M) :
    ‖∫ x in perBox p.L, g x‖ ≤ p.h^3 * p.E ^ (0.001 : ℝ) * M := by
  have sub : closedBall z p.tailRad ⊆ perBox p.L :=
    ((closedBall_subset_closedBall (by pay)).trans (ball_in hz)).trans
    (closedBall_subset_perBox (by pay))
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_perBox _) sub]
  · exact (norm_integral_closedBall_le (by pay) hb).trans (by
      pay [hb z (mem_closedBall_self (by pay))])
  · rintro x ⟨hx, ha⟩
    apply hg
    by_contra bad
    obtain ⟨k, -, d⟩ := exists_perDist_rep (by pay : 0 < p.L) z x
    have near : x + perShift p.L k ∈ closedBall z p.tailRad := d.trans_le (h x bad)
    rw [shift_eq_zero_of_mem_perBox (by pay) hx (sub near), perShift_zero, add_zero] at near
    exact ha near

/-! ## Clipping -/

def cut (p : Cell) (z : R3) : VF → VF :=
  trim z (clipRad p / 2) (clipRad p)

def clip (p : Cell) (z : R3) (f : VF) : VF := periodize p.L (cut p z f)

namespace Clip

private lemma op : Bog.On ℂ (cut p z) (closedBall z (clipRad p)) univ
    (4 * Bog.totalCost) (clipRad p / 2 / Bog.totalCost) := by
  simpa only [Bog.trimCost_half _ (show 0 < clipRad p by pay), sub_half] using!
    Bog.trim_full ℂ z (by pay) (by pay : clipRad p / 2 < clipRad p)

private lemma support : Function.support (cut p z f) ⊆ closedBall z (clipRad p) :=
  Bog.trim_support (by pay) (by pay)

private lemma small (hz : p.SeatedIn A z) :
    Function.support (cut p z f) ⊆ closedBall 0 (p.L / 4) :=
  (support.trans (closedBall_subset_closedBall (by pay))).trans (ball_in hz)

lemma located : Local p z p.tailRad (clip p z f) :=
  (Local.periodize support).weaken (by pay)

lemma add {g : VF} (hf : Continuous f) (hg : Continuous g) :
    clip p z (f + g) = clip p z f + clip p z g := by
  have compact {w} : HasCompactSupport (cut p z w) :=
    .of_support_subset_isCompact (isCompact_closedBall ..) support
  have e : cut p z (f + g) = cut p z f + cut p z g :=
    funext fun _ => op.add hf.continuousOn hg.continuousOn trivial
  rw [clip, e]
  exact periodize_add (by pay) compact compact

variable {M : ℝ}

lemma residual (hz : p.SeatedIn A z) (hf : WellField p.L f) (hM : 0 ≤ M)
    (hb : ∀ x, clipRad p / 2 ≤ perDist p.L z x → ‖f x‖ ≤ M) (x) :
    ‖f x - clip p z f x‖ ≤ p.E ^ (1e-7 : ℝ) * M := by
  obtain ⟨k, hk⟩ := exists_shift_mem_perBox (by pay : 0 < p.L) x
  rw [clip, (periodize_eventuallyEq_shift (by pay) (by pay) hk (small hz)).eq_of_nhds,
    ← hf.per.perShift x k]
  generalize x + perShift p.L k = y at *
  by_cases hy : y ∈ ball z (clipRad p / 2)
  · rw [cut, Bog.trim_inside (by pay) (by pay) (ball_subset_closedBall hy), sub_self, norm_zero]
    pay
  have annulus : ∀ x ∈ closedBall z (clipRad p) \ ball z (clipRad p / 2), ‖f x‖ ≤ M := by
    rintro x ⟨hx, hx'⟩
    apply hb
    rw [perDist_comm, perDist_of_dist_le ((mem_closedBall.mp hx).trans (by pay))]
    exact le_of_not_gt hx'
  have g := (Bog.trim_tail ℂ z (by pay) (by pay)).norm_le hf.cont.continuousOn annulus y hy
  rw [Bog.trimCost_half _ (by pay)] at g
  change ‖cut p z f y‖ ≤ _ at g
  pay [g, hb y (le_perDist_of_box hk (by pay [hz.loc]) (le_of_not_gt hy)), Bog.totalCost_le]

private lemma cut_jet (hr : r ∈ Icc 0 p.h) (j : JetBoundOn 1 1 r f univ M) :
    JetBoundOn 1 1 r (cut p z f) univ (p.E ^ (1e-8 : ℝ) * M) := by
  intro x _
  have d := op (p := p) (z := z) |>.jetOn le_rfl hr.1
    (by pay [hr.1, hr.2, Bog.totalCost_le, Bog.one_le_totalCost])
    (fun y _ => (j y trivial).mono le_rfl (by norm_num) le_rfl) x trivial
  refine ⟨d.smooth, ?_⟩
  simpa only [jetNorm_one] using d.le.trans
    (by pay [Bog.totalCost_le, (j x trivial).nonneg] : _ ≤ p.E ^ (1e-8 : ℝ) * M)

lemma jet (hz : p.SeatedIn A z) (hr : r ∈ Icc 0 p.h) (j : JetBoundOn 1 1 r f univ M) :
    JetBoundOn 1 1 r (clip p z f) univ (p.E ^ (1e-8 : ℝ) * M) :=
  JetBoundOn.periodize (by pay) (by pay) (small hz) (cut_jet hr j)

private lemma cut_div (hf : WellField p.L f) : coordDivergence (cut p z f) = 0 :=
  Bog.trim_solution (by pay) (by pay)
    (fun _ _ => (hf.smooth.of_le (by decide)).contDiffAt)
    (fun x _ => congrFun hf.div x)

lemma div (hz : p.SeatedIn A z) (hf : WellField p.L f) : coordDivergence (clip p z f) = 0 := by
  rw [clip, coordDivergence_periodize (by pay) (by pay) (small hz), cut_div hf, periodize_zero]

end Clip
end

/-! ## Compact impulse -/

/-- Microscale in labels; very small. -/
def micro (p : Cell) (τ : ℝ) : ℝ := p.V ^ (-2000 : ℝ) * τ

namespace Still
attribute [scoped trop_rule] micro.eq_def
end Still

namespace Clip

/-- We pay the size `M` of the source before clipping, times
the clipping radius (with some overhead). To also get derivative
control we can use even a very crude jet bound on the source. -/
structure Potential (p : Cell) (z : R3) (f m : VF) (M : ℝ) : Prop where
  smooth : ContDiff ℝ 1 m
  per : IsPer p.L m
  curl : curl m = clip p z f
  near : Local p z p.tailRad m
  size (x) : ‖m x‖ ≤ p.tailRad * M
  jet {τ} : 0 < τ → τ ≤ 1 → JetBoundOn 1 1 (micro p τ) f univ p.V →
    JetBoundOn 1 1 (p.h / tw τ) m univ (p.tailRad * (M + p.V ^ (-20 : ℝ)))

lemma potential [ImpulseTheory] [cash : KernelCash p]
    (hz : p.SeatedIn A z) (hf : WellField p.L f) {M}
    (hb : ∀ x ∈ closedBall z (clipRad p), ‖f x‖ ≤ M) :
    ∃ m, Potential p z f m M := by
  have hm := (norm_nonneg _).trans (hb z (mem_closedBall_self (by pay)))
  have reg : ContDiff ℝ 1 (cut p z f) :=
    contDiff_iff_contDiffAt.mpr fun x => op.smooth (by simp)
      (fun _ _ => (hf.smooth.of_le (by decide)).contDiffAt) x trivial
  obtain ⟨g, h⟩ := exists_impulse (by pay) reg (cut_div hf) support
    (fun x => op.norm_le hf.cont.continuousOn hb x trivial)
  have hs := ((subset_tsupport g).trans h.support).trans (closedBall_subset_closedBall
    (by pay : _ ≤ p.tailRad))
  have hs' := (hs.trans (closedBall_subset_closedBall (by pay))).trans (ball_in hz)
  refine ⟨periodize p.L g, {
    smooth := contDiff_periodize (by pay) (by pay) hs' h.smooth
    per := isPer_periodize _ _
    curl := by rw [curl_periodize (by pay) (by pay) hs', h.curl_eq]; rfl
    near := Local.periodize hs
    size := norm_periodize_le (by pay) (by pay) hs' (fun x =>
      by pay [Bog.one_le_totalCost, hm, h.bound x, Bog.totalCost_le, cash.impulse])
    jet := ?_ }⟩
  intro τ ht ht1 j
  refine JetBoundOn.periodize (by pay) (by pay) hs' (fun x _ => ⟨h.smooth.contDiffAt, ?_⟩)
  rw [jetNorm_one]
  have r : cutoff p τ ≤ clipRad p := by pay
  have d := h.log_bound (by pay) r (fun y =>
    (cut_jet ⟨by pay, by pay⟩ j y trivial).fderiv_le (by pay) le_rfl) x
  pay [Bog.one_le_totalCost, hm, ht, ht1, h.bound x, cash.impulse, Bog.totalCost_le,
    d, log_cutoff ht ht1 r (by pay)]

end Clip

/-! ## Gauge sweep

Compare Paper I, "A gauge for separated packets". For smooth-ish
packets during a heat stroke, exploit the anisotropy to improve the
pressure bounds. We gauge the impulse so it has very small component
along the shortest axis; the other components (and even their
derivatives) will be small enough because they aren't amplified as
much by the winding. This spreads the support; to aggregate the
impulses later we'll rely on a sparsity condition on the centers.

Here we give a variant of the construction. We integrate over many
translations along the shortest axis, averaging the impulse at the
same time as we add a correcting "wire" term from the vorticity.
The formula lets us use only first derivatives despite needing a
first derivative estimate for the result.
-/

namespace Gauge

section Formula
variable (m f : VF) (e : R3) (L : ℝ)

def sweep (s : ℝ) (y : R3) : C3 :=
  m (y + s • e) + (s-L) • cross (f (y + s • e)) (ofRealVec ℂ e)

def string : VF :=
  L⁻¹ • (fun y => ∫ s in Icc 0 L, sweep m f e L s y)

variable {m f e L}
variable (hm : ContDiff ℝ 1 m) (hf : ContDiff ℝ 1 f)
include hm hf

lemma smooth_sweep :
    ContDiff ℝ 1 (Function.uncurry (sweep m f e L)) := by
  have ht : ContDiff ℝ 1 (fun p : ℝ × R3 => p.2 + p.1 • e) :=
    contDiff_snd.add (contDiff_fst.smul contDiff_const)
  exact (hm.comp ht).add
    ((contDiff_fst.sub contDiff_const).smul (contDiff_cross (hf.comp ht) contDiff_const))

lemma reg {S} : SpatialContDiffOn 1 (sweep m f e L) S :=
  cxOn_of_contDiffAt fun _ _ => (smooth_sweep hm hf).contDiffAt

lemma smooth : ContDiff ℝ 1 (string m f e L) :=
  (contDiff_iff_contDiffAt.mpr fun _ =>
    SpatialContDiffOn.integral_contDiffAt (hf := (reg hm hf)) volume (by decide) isCompact_Icc
      Filter.univ_mem).const_smul L⁻¹

lemma curl_sweep (hc : curl m = f) (hd : coordDivergence f = 0) (s x) :
    curl (sweep m f e L s) x =
      f (x + s • e) + (s-L) • fderiv ℝ f (x + s • e) e := by
  have df := hf.differentiable (by simp) (x + s • e)
  let a : C3 := ofRealVec ℂ e
  rw [show sweep m f e L s =
      (fun y => m y + (s-L) • cross (f y) a) ∘ (fun x => x + s • e) from rfl,
    Function.comp_def,
    curl_op.comp_add_right (fun y => m y + (s-L) • cross (f y) a),
    curl_op.add (g := fun y => (s-L) • cross (f y) a)
      (hm.differentiable (by simp) _)
      ((differentiableAt_cross df (differentiableAt_const a)).const_smul (s-L)),
    hc, curl_op.restrict.const_smul, curl_cross df (differentiableAt_const a),
    hd, coordDivergence_op.const, advect_const,
    advect_ofRealVec (𝕜 := ℂ) (fun _ => e), advect_eq_fderiv]
  simp

lemma curl_string (hL : 0 < L) (hc : curl m = f) (hd : coordDivergence f = 0) :
    curl (string m f e L) = f := by
  funext x
  have der (s : ℝ) :
      HasDerivAt (fun s => (s-L) • f (x + s • e))
        (curl (sweep m f e L s) x) s := by
    rw [curl_sweep hm hf hc hd]
    have a : HasDerivAt (fun s => x + s • e) e s := by
      simpa using ((hasDerivAt_id' s).smul_const e).const_add x
    have b := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s a
    simpa [add_comm] using! ((hasDerivAt_id' s).sub_const L).smul b
  rw [string, curl_op.restrict.const_smul_pi, Pi.smul_apply,
    KernelOperators.op_integral curl_op
      ((reg hm hf).smoothIntegrand (by decide) isCompact_Icc isOpen_univ) le_rfl,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => der s)]
  · simp [hL.ne']
  · have r := SpatialContDiffOn.diffOp (reg (e := e) (L := L) (S := univ) hm hf) curl_op
      (by decide : (0 : ℕ∞ω) + 1 ≤ 1)
    exact ((continuousOn_univ.mp r.continuousOn).comp
      (continuous_id.prodMk (continuous_const (y := x)))).intervalIntegrable ..

end Formula

/-- Use the short time spent in the original support. -/
private lemma sparse {g : ℝ → VF} {e : R3} {L B l h : ℝ}
    (he : ‖e‖ = 1) (hr : 0 < r) (hL : L ∈ Icc 0 (l/2))
    (hg : SpatialContDiffOn 1 g univ)
    (hs : ∀ s y, g s y ≠ 0 → perDist l z (y + s • e) ≤ r)
    (x) (hb : ∀ s ∈ Icc 0 L, JetBoundAt 1 1 h (g s) x B) :
    JetBoundAt 1 1 h (fun y => ∫ s in Icc 0 L, g s y) x (4*r*B) := by
  let I := Icc 0 L ∩ {s | perDist l z (x + s • e) ≤ 2*r}
  have hc : IsCompact I := isCompact_Icc.inter_right
    (isClosed_le ((continuous_perDist ..).comp
      (continuous_const.add (continuous_id.smul continuous_const))) continuous_const)
  have vol : volume.real I ≤ 4*r := calc
    _ ≤ diam I := ENNReal.toReal_mono hc.isBounded.ediam_ne_top (Real.volume_le_diam I)
    _ ≤ 4*r := by
      refine diam_le_of_forall_dist_le (by positivity) ?_
      rintro s ⟨hs, a⟩ t ⟨ht, b⟩
      have d : dist (x + s • e) (x + t • e) = dist s t := by
        rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, he, mul_one]; rfl
      rw [← d, ← perDist_of_dist_le (d.trans_le ((Real.dist_le_of_mem_Icc hs ht).trans
        (by simpa using hL.2)))]
      refine (perDist_triangle _ _ z _).trans ?_
      rw [perDist_comm, show 4*r = 2*r + 2*r by ring]
      exact add_le_add a b
  have j := SpatialContDiffOn.jetAt_integral_const
    (hf := (hg.mono (subset_univ _))) volume hc Filter.univ_mem
    (fun s hs => hb s hs.1)
  refine (j.weaken (mul_le_mul_of_nonneg_right vol
    (hb 0 (left_mem_Icc.mpr hL.1)).nonneg)).congr ?_
  filter_upwards [closedBall_mem_nhds x hr] with y hy
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc inter_subset_left ?_
  rintro s ⟨i, out⟩
  by_contra h
  refine out ⟨i, (perDist_triangle _ _ (y+s • e) _).trans ?_⟩
  rw [two_mul, perDist_add_right]
  exact add_le_add (hs s y h) ((perDist_le ..).trans hy)

variable {m : VF} {e : R3} {L : ℝ}

lemma source (hm : Local p z r m) (hf : Local p z r f)
    {s y} (h : sweep m f e L s y ≠ 0) : perDist p.L z (y + s • e) ≤ r := by
  by_cases a : m (y + s • e) = 0
  · exact hf _ (fun b => h (by simp [sweep, a, b]))
  exact hm _ a

lemma located (he : ‖e‖ = 1) (hm : Local p z r m) (hf : Local p z r f) :
    Local p z (r+L) (string m f e L) := by
  intro x hx
  by_contra bad
  apply hx
  rw [string, Pi.smul_apply, setIntegral_eq_zero_of_forall_eq_zero, smul_zero]
  intro s hs
  by_contra n
  apply bad
  refine (perDist_triangle _ _ (x + s • e) _).trans
    (add_le_add (source hm hf n) ((perDist_le ..).trans ?_))
  rw [dist_self_add_left, norm_smul, he, mul_one, Real.norm_of_nonneg hs.1]
  exact hs.2

/-- Cross with e. -/
def transverse (e : R3) : C3 →L[ℝ] C3 :=
  ((crossCLM ℂ).flip (ofRealVec ℂ e)).restrictScalars ℝ

lemma transverse_apply (v : C3) :
    transverse e v = cross v (ofRealVec ℂ e) := rfl

lemma jet_sweep {h M N : ℝ} (T : C3 →L[ℝ] C3)
    (hm : JetBoundOn 1 1 h m univ M)
    (hf : JetBoundOn 1 1 h f univ N)
    (s) (hs : s ∈ Icc 0 L) (x) :
    JetBoundAt 1 1 h (T ∘ sweep m f e L s) x
      (‖T‖ * M + L * (‖T.comp (transverse e)‖ * N)) := by
  rw [show T ∘ sweep m f e L s =
    (fun y =>
      let b := s • e + y
      T (m b) + (s-L) • T.comp (transverse e) (f b)) from by
        funext y
        simp only [Function.comp_apply, sweep, map_add, map_smul,
          ContinuousLinearMap.comp_apply, transverse_apply, add_comm y] ]
  have hm' := hm (s • e + x) trivial
  have hf' := hf (s • e + x) trivial
  have hl : ‖s-L‖ ≤ L := by
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)]
    exact sub_le_self _ hs.1
  exact (hm'.shift.map T).add
    (((hf'.shift.map _).const_smul (s-L)).weaken (by pay [hl, hf'.nonneg]))

lemma jet_string {h M N : ℝ} (T : C3 →L[ℝ] C3)
    (hm : JetBoundOn 1 1 h m univ M)
    (hf : JetBoundOn 1 1 h f univ N)
    (sm : Local p z r m)
    (sf : Local p z r f)
    (he : ‖e‖ = 1) (hr : 0 < r) (hL : L ∈ Icc 0 (p.L/2)) (x) :
    JetBoundAt 1 1 h (T ∘ string m f e L) x
      (L⁻¹ * (4*r * (‖T‖ * M + L * (‖T.comp (transverse e)‖ * N)))) := by
  have hg : SpatialContDiffOn 1 (sweep m f e L) univ := reg hm.contDiff hf.contDiff
  rw [show T ∘ string m f e L = fun y => L⁻¹ • ∫ s in Icc 0 L, T (sweep m f e L s y) from by
    funext y
    rw [Function.comp_apply, string, Pi.smul_apply, map_smul, T.integral_comp_comm]
    exact ((continuousOn_univ.mp hg.continuousOn).comp
      (continuous_id.prodMk continuous_const)).integrableOn_Icc]
  refine ((sparse he hr hL (hg.postcomp _ T.contDiff)
    (fun _ _ n => source sm sf (fun h => n (by rw [h, map_zero]))) x
    (fun s hs => jet_sweep T hm hf s hs x)).const_smul L⁻¹).weaken ?_
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hL.1)]

end Gauge

open Lens Passive

namespace Still

variable {k : Kind} {A : Set R3} {F : Motion} {t : ℝ}
variable (q : Still p k A F t)

def axis : R3 := q.axes (unitVec 0)

/-- The dangerous amplification of an impulse, factored from
the action of the inverse transpose differential. -/
def boost : C3 →L[ℝ] C3 :=
  (ofRealMat ℂ (transp q.stretch)).restrictScalars ℝ

lemma norm_axis : ‖q.axis‖ = 1 := by simp [axis]

lemma norm_boost : ‖q.boost‖ ≤ q.d⁻¹ := by
  rw [boost, ContinuousLinearMap.norm_restrictScalars, norm_ofRealMat, norm_transp]
  exact q.ord.norm_stretch

lemma boost_coord (v : C3) (i) :
    q.boost v i = dot v (ofRealVec ℂ (q.stretch (unitVec i))) := by
  rw [boost, ContinuousLinearMap.coe_restrictScalars',
    ofRealMat_transp, transp_apply, ofRealMat_unitVec]

lemma boost_transverse_short (v) :
    q.boost (Gauge.transverse q.axis v) 0 = 0 := by
  rw [q.boost_coord, Gauge.transverse_apply, Depth.stretch_unitVec, map_smul]
  change dot _ (_ • (ofRealVec ℂ q.axis)) = _
  rw [← Complex.coe_smul, dot_smul_right, dot_comm, dot_cross]
  simp

lemma boost_transverse :
    ‖q.boost.comp (Gauge.transverse q.axis)‖ ≤ 3 / q.e := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by pay) (fun v => ?_)
  have h (i : Fin 3) : ‖q.boost (Gauge.transverse q.axis v) i‖ ≤ ‖v‖ / q.e := by
    by_cases hi : i = 0
    · rw [hi, q.boost_transverse_short, norm_zero]
      pay
    rw [q.boost_coord, Gauge.transverse_apply]
    refine (norm_dot_le ..).trans ?_
    rw [norm_ofRealVec, Depth.stretch_unitVec, norm_smul, LinearIsometryEquiv.norm_map, norm_unitVec]
    have hi' : q.e ≤ q.scale i := by
      fin_cases i
      · exact (hi rfl).elim
      · exact le_rfl
      · exact q.ord.e_le_m
    pay [hi', norm_cross_le v (ofRealVec ℂ q.axis),
      norm_ofRealVec (𝕜 := ℂ) q.axis, q.norm_axis]
  exact (norm_le_three_mul _ h).trans (by pay)

/-- For a sufficiently regular source during a heating excursion,
gauge before the boost; get a tiny impulse even including that
amplification. This is the main estimate for smooth proxies. -/
lemma gauged [KernelCash p] [ImpulseTheory] (q : Still p .heat A F t)
    (hz : p.SeatedIn A z) (hf : WellField p.L f)
    (j : JetBoundOn 1 1 p.h f univ (p.unit * p.E ^ (6 : ℝ))) :
    ∃ m : VF, ContDiff ℝ 1 m ∧ curl m = clip p z f ∧ Local p z (lineRad p) m ∧
      JetBoundOn 1 1 p.h (q.boost ∘ m) univ (p.E ^ (-6 : ℝ) / p.V) := by
  obtain ⟨m, h⟩ := Clip.potential hz hf (fun x _ => (j x trivial).norm_le)
  let L := p.h * p.E ^ (13 : ℝ)
  have c := Clip.jet hz ⟨by pay, le_rfl⟩ j
  have d := h.jet zero_lt_one le_rfl (fun x hx => ((j x hx).shrink (by pay)).weaken (by pay))
  rw [tw, Real.one_rpow, div_one] at d
  refine ⟨Gauge.string m _ q.axis L, Gauge.smooth h.smooth c.contDiff,
    Gauge.curl_string h.smooth c.contDiff (by pay) h.curl (Clip.div hz hf),
    (Gauge.located q.norm_axis h.near Clip.located).weaken (by pay), fun x _ =>
      (Gauge.jet_string _ d c h.near Clip.located q.norm_axis (by pay)
        ⟨by pay, by pay⟩ x).weaken ?_⟩
  pay [q.norm_boost, q.boost_transverse, q.view.safe.heat_e (.inl rfl)]

end Still
end VorticityPreparation.LocalizedVorticity.Stroke

end

end OAI.MathematicalPhysics.NavierStokes
