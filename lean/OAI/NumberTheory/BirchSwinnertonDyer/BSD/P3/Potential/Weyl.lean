module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Weak
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Harmonic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.Atomic
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Weyl lemma for locally integrable potentials

Regularize by shrinking smooth bumps; the mollifications are harmonic by
the distributional equation. A fixed radial mollifier fixes harmonic
functions. Commute the two mollifiers and take limits.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

namespace BSD.P3.Potential

namespace Weyl
open Plane
open scoped Convolution

private noncomputable abbrev M := ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)

variable {f g h : ℂ → ℝ} {z : ℂ} {r : ℝ}

private lemma assoc (hf : LocallyIntegrable f)
    (g1 : Continuous g) (g2 : HasCompactSupport g)
    (h1 : Continuous h) (h2 : HasCompactSupport h) :
    (g ⋆[M, volume] f) ⋆[M, volume] h = g ⋆[M, volume] (f ⋆[M, volume] h) := by
  have hn : LocallyIntegrable (fun z => ‖f z‖) := by
    intro z
    obtain ⟨s,hs,hi⟩ := hf z
    exact ⟨s,hs,hi.norm⟩
  funext z
  exact convolution_assoc M M M M (fun x y z => mul_assoc x y z)
    g1.aestronglyMeasurable hf.aestronglyMeasurable h1.aestronglyMeasurable
    (Eventually.of_forall (g2.convolutionExists_left _ g1 hf))
    (Eventually.of_forall (h2.norm.convolutionExists_right _ hn h1.norm))
    (g2.norm.convolutionExists_left _ g1.norm
      (h2.norm.continuous_convolution_right _ hn h1.norm).locallyIntegrable z)

private lemma comm (g f : ℂ → ℝ) : g ⋆[M, volume] f = f ⋆[M, volume] g := by
  rw [← convolution_flip]
  suffices M.flip = M by rw [this]
  refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
  exact mul_comm y x

private lemma D_conv (hf : LocallyIntegrable f) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (v) : D v (f ⋆[M, volume] g) = f ⋆[M, volume] D v g := by
  funext z
  rw [D, (hc.hasFDerivAt_convolution_right M hf (hg.of_le (by decide)) z).fderiv,
    convolution_def, ContinuousLinearMap.integral_apply]
  · rfl
  · exact (hc.fderiv ℝ).convolutionExists_right (M.precompR ℂ) hf
      (hg.continuous_fderiv (by decide)) z

private lemma lap_conv (hf : LocallyIntegrable f) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (z) :
    Δ (f ⋆[M, volume] g) z = ∫ w, f w * Δ g (z-w) := by
  have h2 (w) := (hg.of_le (m := 2) (by decide)).contDiffAt (x := w)
  have hd {u : ℂ → ℝ} (h : ContDiff ℝ ∞ u) (v) : ContDiff ℝ ∞ (D v u) :=
    contDiff_iff_contDiffAt.mpr fun _ => D_smooth h.contDiffAt (by simp) _
  have ht {u : ℂ → ℝ} (h : HasCompactSupport u) (v) : HasCompactSupport (D v u) :=
    h.mono' ((subset_tsupport _).trans (D_support _))
  have hh (v) : D v (D v (f ⋆[M, volume] g)) z = ∫ w, f w * D v (D v g) (z-w) := by
    rw [D_conv hf hg hc, D_conv hf (hd hg _) (ht hc _)]
    rfl
  have hi (v) : Integrable (fun w => f w * D v (D v g) (z-w)) :=
    (ht (ht hc v) v).convolutionExists_right M hf (hd (hd hg v) v).continuous z
  have hm : ContDiff ℝ 2 (f ⋆[M, volume] g) :=
    (hc.contDiff_convolution_right M hf hg).of_le (by decide)
  rw [lapD hm.contDiffAt, hh, hh, ← integral_add (hi _) (hi _)]
  simp_rw [lapD (h2 _), mul_add]

private lemma supp_sub (hg : support g ⊆ closedBall 0 r) (w) :
    support (fun y => g (w-y)) ⊆ closedBall w r := by
  intro y hy
  have hh : w - y ∈ closedBall 0 r := hg hy
  rwa [mem_closedBall, dist_comm, dist_eq_norm, ← dist_zero_right (w-y)]

private lemma compact_of (hg : support g ⊆ closedBall z r) : HasCompactSupport g :=
  (isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) (closure_minimal hg isClosed_closedBall)

private lemma harmonic_conv (hf : LocallyIntegrable f)
    (hc : HasCurvature f 0 (ball z (4*r))) (hg : ContDiff ℝ ∞ g)
    (hs : support g ⊆ closedBall 0 r) :
    HarmonicOnNhd (f ⋆[M, volume] g) (ball z (3*r)) := by
  intro x hx
  refine ⟨(((compact_of hs).contDiff_convolution_right M hf hg).of_le
    (by decide)).contDiffAt, ?_⟩
  filter_upwards [isOpen_ball.mem_nhds hx] with w hw
  have he : tsupport (fun y => g (w-y)) ⊆ ball z (4*r) := by
    refine (closure_minimal (supp_sub hs w) isClosed_closedBall).trans ?_
    intro y hy
    rw [mem_ball] at hw ⊢
    linarith [dist_triangle y w z, mem_closedBall.mp hy]
  have t := hc.test (fun y => g (w-y)) (by fun_prop) (compact_of (supp_sub hs w)) he
  have hh (y) : Δ (fun y => g (w-y)) y = Δ g (w-y) := by
    have ha : AnalyticAt ℂ (fun y => w-y) y := by fun_prop
    simpa only [comp_def, ((hasDerivAt_id' y).const_sub w).deriv, norm_neg, norm_one, one_pow, one_mul] using
      lap_comp (hg.of_le (by decide)).contDiffAt ha
  rw [lap_conv hf hg (compact_of hs)]
  simp_rw [hh, Mass.integral_zero, mul_zero] at t
  exact t

private lemma fixed (hg : HarmonicOnNhd g (closedBall z r))
    {p : ℝ → ℝ} (hp : ∀ w, h w = p ‖w‖)
    (hh : Continuous h) (hs : support h ⊆ closedBall 0 r) (hi : (∫ w, h w) = 1) :
    (g ⋆[M, volume] h) z = g z := by
  have he {u : ℂ → ℝ} (hu : HarmonicOnNhd u (closedBall z r)) :
      (∫ w, u w * h (z-w)) = ∫ t in Ioc 0 r, 2 * π * t * (p t * u z) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall z r)]
    · have hc := (hu.continuousOn.mul
          (hh.comp ((continuous_const (y := z)).sub continuous_id')).continuousOn).integrableOn_compact
          (isCompact_closedBall ..) (μ := volume)
      rw [(polar_closedBall (f := fun w => u w * h (z-w)) hc).1]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      have h1 := _root_.InnerProductSpace.HarmonicOnNhd.circleAverage_eq (R := t) (hu.mono
        (closedBall_subset_closedBall (by rw [abs_of_pos ht.1]; exact ht.2)))
      have h2 : EqOn (fun w => u w * h (z-w)) (fun w => p t • u w) (sphere z |t|) := by
        intro w hw
        dsimp
        rw [hp, ← dist_eq_norm, dist_comm, mem_sphere.mp hw, abs_of_pos ht.1,
          mul_comm]
      dsimp
      rw [circleAverage_congr_sphere h2, circleAverage_fun_smul, h1, smul_eq_mul]
    · intro w hw
      exact mul_eq_zero_of_right _ (not_not.mp (fun hx => hw (supp_sub hs z hx)))
  change (∫ w, g w * h (z-w)) = g z
  rw [he hg, ← he (u := fun _ => g z) (fun _ _ => harmonicAt_const _),
    integral_const_mul, integral_sub_left_eq_self, hi, mul_one]

private lemma radial (hr : 0 < r) :
    ∃ h : ℂ → ℝ, ∃ p : ℝ → ℝ, (∀ w, h w = p ‖w‖) ∧ ContDiff ℝ ∞ h ∧
      support h ⊆ closedBall 0 r ∧ (∫ w, h w) = 1 := by
  let p := fun t : ℝ => smoothTransition (r^2 - t^2)
  let h := fun z : ℂ => p ‖z‖
  have hd : ContDiff ℝ ∞ h :=
    smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.norm_sq ℝ))
  have hs : support h ⊆ closedBall 0 r := by
    intro z hz
    rw [mem_closedBall_zero_iff]
    by_contra! he
    exact hz (smoothTransition.zero_of_nonpos (by nlinarith))
  let c := ∫ w, h w
  have hi : 0 < c := integral_pos_of_integrable_nonneg_nonzero hd.continuous
    (hd.continuous.integrable_of_hasCompactSupport (compact_of hs))
    (fun _ => smoothTransition.nonneg _) (x := 0) (by
      simp [h, p, smoothTransition.zero_iff_nonpos, hr.ne'])
  refine ⟨fun w => h w / c, fun t => p t / c, fun _ => rfl, hd.div_const _, ?_, ?_⟩
  · intro w hw
    exact hs (left_ne_zero_of_mul (by simpa [mem_support,div_eq_mul_inv] using hw))
  · rw [integral_div, div_self hi.ne']

private lemma disk (hr : 0 < r) (hf : LocallyIntegrable f)
    (hc : HasCurvature f 0 (ball z (4*r))) :
    HasHarmonicRep f (ball z r) := by
  obtain ⟨h,p,hp,hd,hs,hi⟩ := radial hr
  refine ⟨f ⋆[M, volume] h, (harmonic_conv hf hc hd hs).mono
    (ball_subset_ball (by linarith)), ?_⟩
  obtain ⟨ε,_,hε,h0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let b : ℕ → ContDiffBump (0 : ℂ) := fun n => ⟨ε n / 2, ε n,
    half_pos (hε n), half_lt_self (hε n)⟩
  have hb : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) := h0
  have h1 := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) hb
    (Eventually.of_forall fun n => by change ε n ≤ 2 * (ε n / 2); linarith) hf
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae h1] with w hw hfw
  have h2 := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
    hb ((compact_of hs).continuous_convolution_right M hf hd.continuous) w
  refine tendsto_nhds_unique hfw (h2.congr' ?_)
  filter_upwards [hb.eventually (ge_mem_nhds hr)] with n hn
  let g := (b n).normed volume
  have gs : support g ⊆ closedBall 0 r := by
    rw [ContDiffBump.support_normed_eq]
    exact ball_subset_closedBall.trans (closedBall_subset_closedBall hn)
  have gd : ContDiff ℝ ∞ g := (b n).contDiff_normed
  change (g ⋆[M, volume] (f ⋆[M, volume] h)) w = (g ⋆[M, volume] f) w
  rw [← assoc hf gd.continuous (compact_of gs) hd.continuous (compact_of hs), comm g f]
  have sub : closedBall w r ⊆ ball z (3*r) := by
    intro y hy
    rw [mem_ball]
    linarith [dist_triangle y w z, mem_closedBall.mp hy, mem_ball.mp hw]
  exact fixed ((harmonic_conv hf hc gd gs).mono sub) hp hd.continuous hs hi

theorem local_rep {s : Set ℂ} (hf : HasCurvature f 0 s) (hz : z ∈ s) :
    AtomicAt f z ∧ residue f z = 0 := by
  obtain ⟨R,hR,hs⟩ := nhds_basis_closedBall.mem_iff.mp (hf.isOpen.mem_nhds hz)
  let g := (closedBall z R).indicator f
  have he : AEOn f g (ball z R) :=
    AEOn.of_eqOn isOpen_ball fun _ hw => (indicator_of_mem (ball_subset_closedBall hw) f).symm
  have hi : Integrable g := (integrable_indicator_iff measurableSet_closedBall).mpr
    (hf.locallyIntegrable.integrableOn_compact_subset hs (isCompact_closedBall ..))
  have hc := (hf.mono isOpen_ball (ball_subset_closedBall.trans hs)).congr he
  have hr : HasHarmonicRep f (ball z (R/4)) := by
    apply HasHarmonicRep.congr _ (he.mono (ball_subset_ball (by linarith))).symm
    apply disk (by positivity) hi.locallyIntegrable
    rwa [show 4 * (R/4) = R by ring]
  have hz' : z ∈ ball z (R/4) := mem_ball_self (by positivity)
  exact ⟨hr.atomic isOpen_ball _ hz', hr.residue_zero isOpen_ball _ hz'⟩

end Weyl

theorem HasCurvature.hasHarmonicRep_proof {f : ℂ → ℝ} {μ : Mass} {s : Set ℂ}
    (hf : HasCurvature f μ s)
    (h : ∀ z r, 0 < r → closedBall z r ⊆ s → μ.eval (closedBall z r) = 0) :
    HasHarmonicRep f s := by
  have hc := hf.congr_eval_proof .zero (by simpa using h)
  exact AtomicOn.hasHarmonicRep (fun _ hz => (Weyl.local_rep hc hz).1)
    hf.isOpen (fun _ hz => (Weyl.local_rep hc hz).2)

theorem Normalized.rigid_proof {f : ℂ → ℝ} {μ : Mass}
    (hf : Normalized f) (hc : HasCurvature f μ)
    (h : ∀ z r, 0 < r → μ.eval (closedBall z r) = 0) : f =ᵐ[volume] 0 := by
  obtain ⟨g,hg,he⟩ := hc.hasHarmonicRep_proof (fun z r hr _ => h z r hr)
  rw [aeOn_univ] at he
  rwa [← (hf.congr_proof he).harmonic_rigid hg]

theorem Normalized.unique_proof {f g : ℂ → ℝ} {μ ν : Mass}
    (hf : Normalized f) (hg : Normalized g)
    (hc : HasCurvature f μ) (hd : HasCurvature g ν)
    (h : ∀ z r, 0 < r → μ.eval (closedBall z r) = ν.eval (closedBall z r)) :
    f =ᵐ[volume] g := by
  have hs : f - g =ᵐ[volume] 0 := by
    apply (hf.sub_proof hg).rigid_proof (hc.sub hd)
    intro z r hr
    rw [Mass.eval_sub (hc.finite.total (isCompact_closedBall ..) (subset_univ _))
      (hd.finite.total (isCompact_closedBall ..) (subset_univ _)), h z r hr, sub_self]
  exact hs.mono fun _ => sub_eq_zero.mp

end BSD.P3.Potential

end
end OAI.NumberTheory.BirchSwinnertonDyer
