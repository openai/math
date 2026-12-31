module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Quad.Flight
public import OAI.Analysis.PotentialTheory.BiotSavart.Newton

/-! # Two-cutoff kernel estimates

We will use the Green window on slices to solve approximately for
a Laplacian. Here we obtain jet estimates treating the kernel as a
function of the *slice height*, leaving the horizontal argument
fixed (this argument will be integrated out). This avoids any
inverse powers of the small cutoff radius. We also record the
orders of kernel and mollifier support.

The cutoffs are wide enough apart to give a very small error,
even though we are estimating the residual by uniform norm
rather than using cancellation after applying a singular integral.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.PotentialTheory.BiotSavart OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open Set Metric Filter
open scoped ContDiff Topology

namespace VorticityPreparation.LocalizedVorticity.Quad
open Lens Quadratic LogProfile
open scoped StrokePay PocketPay FastVector

abbrev fine (p : Cell) := p.E ^ (-15 : ℝ)
abbrev wide (p : Cell) := p.E ^ (15 : ℝ)

variable {p : Cell}

private lemma primitive_jet [Cash p] {t : ℝ} (h : 0 ≤ t) (ht : t ≤ p.V) :
    JetBoundAt 6 1 (t / 2) primitive t (cap p) := by
  rcases le_or_gt t 2 with hl | hl
  · exact (Cash.rounded (p := p) t ⟨h, hl⟩).shrink (by pay)
  · have hp : 0 < t := by pay
    have hj := (jetAt_log_half (k := 6) (σ := 1) hp.ne').const_smul (-(1 / 2 : ℝ))
    rw [abs_of_pos hp] at hj
    have hlog := Real.log_nonneg (by pay : 1 ≤ t)
    refine (hj.weaken (by rw [norm_neg]; pay [hlog, Real.log_le_log hp ht])).congr ?_
    filter_upwards [lt_mem_nhds hl] with y hy
    rw [primitive_hi hy.le, smul_eq_mul]
    ring

lemma green_jet [Cash p] {P : R3 → Pair} {x : R3}
    (hj : JetBoundAt 6 1 (res p) P x (cap p)) (hf : (P x).Fit (cap p)) (w : R2) :
    JetBoundAt 6 1 (scale p) (fun y => (P y).green (fine p) (wide p) w) x (cap p ^ 6) := by
  have hu := Pair.jet_S hj (.const w)
  by_cases hw : (P x).S w ≤ 2 * wide p ^ 2
  · have hs := (hf.S_both w).1
    have inner (r : ℝ) (hr : fine p ≤ r) :
        JetBoundAt 6 1 (scale p) (fun y => primitive ((P y).S w / r ^ 2)) x (cap p) := by
      simp_rw [div_eq_mul_inv]
      have h := hu.mul (.const (r ^ 2)⁻¹)
      exact (primitive_jet (by pay) (by pay)).comp'
        (f := fun y => (P y).S w * (r ^ 2)⁻¹) h.smooth
        ((h.taper (by pay) (by pay)).trans (by pay))
    have ht : ‖Real.log (wide p) - Real.log (fine p)‖ ≤ cap p := by
      have e : fine p = (wide p)⁻¹ := by pay
      rw [e, Real.log_inv, sub_neg_eq_add]
      pay [Real.log_nonneg (by pay : 1 ≤ wide p),
        Real.log_le_log (by pay) (by pay : wide p ≤ p.V)]
    exact ((Pair.jet_coeff (P := P) hf hj (scale_small p) (Cash.paid (p := p))).mul
      (((inner _ le_rfl).sub (inner _ (by pay))).add (.const _))).weaken (by pay)
  · refine ((JetBoundAt.const (0 : ℝ)).weaken (by pay)).congr ?_
    filter_upwards [hu.smooth.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge hw))] with y hy
    exact window_hi _ (by pay) (by pay) (by pay [hy.le]) hy.le

lemma green_far [Cash p] {r : Pair} (hf : r.Fit (cap p)) {w}
    (hw : r.green (fine p) (wide p) w ≠ 0) :
    ‖w‖ ≤ p.E ^ 16 := by
  pay [(hf.S_both w).1, r.support_green _ _ (by pay) (by pay) hw]

lemma bump_fine [Cash p] {r : Pair} (hf : r.Fit (cap p)) {w}
    (hw : r.bump (fine p) w ≠ 0) :
    ‖w‖ ≤ p.E ^ (-14.9 : ℝ) := by
  pay [(hf.S_both w).1, r.support_bump _ (by pay) hw]

lemma bump_wide [Cash p] {r : Pair} (hf : r.Fit (cap p)) (w) :
    ‖r.bump (wide p) w‖ ≤ p.E ^ (-29 : ℝ) := by
  rw [Pair.bump, Pair.strength_eq]
  have h := Cash.high (p := p) (r.S w / wide p ^ 2) (by pay [Pair.S_nonneg hf.D_pos w])
  pay [h, hf.strength_bounds (Cash.paid (p := p))]

/-! ## The impulse as source term -/

open _root_.MeasureTheory

/-- Radius needed for compact impulse. -/
abbrev rim (p : Cell) := 2 * spanN p.N

/-- Band for parametrix support. -/
def band (p : Cell) := {x : R3 | ‖x‖ ≤ p.E ^ 17 ∧ |x 2| ≤ rim p}

lemma closed_band (p) : IsClosed (band p) :=
  (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le (EuclideanSpace.proj 2 : R3 →L[ℝ] ℝ).continuous.abs continuous_const)

lemma band_inner [Cash p] : closedBall 0 (rim p) ⊆ band p := fun x hx =>
  ⟨(mem_closedBall_zero_iff.mp hx).trans (by pay []),
    (PiLp.norm_apply_le x 2).trans (mem_closedBall_zero_iff.mp hx)⟩

/-- Localized impulse used as input to the kernel. -/
structure Drum (p : Cell) (I : R3 → R3) : Prop where
  smooth : ContDiff ℝ ∞ I
  support : tsupport I ⊆ closedBall 0 (rim p)
  jet : JetBoundOn 6 1 1 I univ (cap p)

/-- Response on one scalar component to slice kernel K. -/
def echo (K : R2 → ℝ) (I : R3 → R3) (i : Fin 3) (x : R3) :=
  conv K (compo (x 2) i I) (hor x)

lemma echo_eq (K I i x) : echo K I i x = ∫ w, K w * I (x - up w) i := by
  have h (w) : pt (x 2) (hor x - w) = x - up w := by
    rw [pt, map_sub, sub_add_eq_add_sub, ← pt, pt_hor]
  simp only [echo, conv, compo, h]

private def spot (p : Cell) (x : R3) := closedBall (hor x) (rim p + 1)

private lemma vol_spot [Cash p] (x) : volume.real (spot p x) ≤ cap p ^ 2 := by
  rw [spot, area_eq (by pay)]
  pay [area_nonneg, Cash.vol (p := p)]

namespace Drum
variable {I : R3 → R3} (h : Drum p I)
include h

lemma compact : HasCompactSupport I :=
  (isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) h.support

lemma coord (x i) : ‖I x i‖ ≤ cap p :=
  (PiLp.norm_apply_le ..).trans (h.jet _ (mem_univ _)).norm_le

private lemma inside {x i} (hi : I x i ≠ 0) : ‖x‖ ≤ rim p := by
  refine mem_closedBall_zero_iff.mp (h.support (subset_tsupport _ ?_))
  exact fun hx => hi (by rw [hx]; rfl)

private lemma echo_spot (K i x) {y} (hy : dist y x ≤ 1) :
    echo K I i y = ∫ w in spot p x, K w * I (y - up w) i := by
  rw [echo_eq]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => ?_).symm
  by_contra hn
  apply hw
  have hr := h.inside (right_ne_zero_of_mul hn)
  have hs := norm_hor (y - up w)
  rw [map_sub, show hor (up w) = w by simpa [pt] using hor_pt 0 w, ← dist_eq_norm, dist_comm] at hs
  exact (dist_triangle ..).trans (add_le_add (hs.trans hr)
    (by rw [dist_eq_norm, ← map_sub]; exact (norm_hor _).trans hy))

private lemma shift (x w i) : ‖I (x - up w) i - I x i‖ ≤ cap p * ‖w‖ := by
  simpa using (h.jet.coord i).norm_sub_le_unit (by decide) convex_univ
    (mem_univ (x - up w)) (mem_univ x)

lemma echo_mollifier [Cash p] {r : Pair} (hf : r.Fit (cap p)) (i x) :
    ‖echo (r.bump (fine p) - r.bump (wide p)) I i x - I x i‖ ≤ p.E ^ (-14.7 : ℝ) := by
  let f := r.bump (fine p)
  let g := r.bump (wide p)
  have F : Integrable f := r.integrable_bump _ hf.D_pos (by pay)
  have G : Integrable g := r.integrable_bump _ hf.D_pos (by pay)
  have mass_one : ∫ w, f w = 1 := r.integral_bump _ hf.D_pos (by pay)
  have hm {a : R2 → ℝ} (ha : Integrable a volume) :
      Integrable (fun w => a w * I (x - up w) i) :=
    ha.mul_bdd
      ((EuclideanSpace.proj i : R3 →L[ℝ] ℝ).continuous.comp (h.smooth.continuous.comp
        ((continuous_const (y := x)).sub up.continuous))).aestronglyMeasurable
      (Eventually.of_forall fun _ => h.coord _ _)
  have h1 : ‖echo f I i x - I x i‖ ≤ p.E ^ (-14.8 : ℝ) := by
    rw [echo_eq, show I x i = ∫ w, f w * I x i by rw [integral_mul_const, mass_one, one_mul],
      ← integral_sub (hm F) (F.mul_const _)]
    refine (norm_integral_le_of_norm_le (F.mul_const (p.E ^ (-14.8 : ℝ)))
      (Eventually.of_forall fun w => ?_)).trans (by rw [integral_mul_const, mass_one, one_mul])
    rw [← mul_sub]
    by_cases hw : f w = 0
    · simp [hw]
    have hw' : 0 ≤ f w := r.bump_nonneg _ hf.D_pos w
    pay [hw', bump_fine hf hw, h.shift x w i]
  have h2 : ‖echo g I i x‖ ≤ p.E ^ (-28 : ℝ) := by
    rw [h.echo_spot _ _ x (by simp)]
    refine (norm_setIntegral_le_of_norm_le_const (s := spot p x)
      (C := p.E ^ (-29 : ℝ) * cap p)
      (isCompact_closedBall ..).measure_lt_top (fun w _ => ?_)).trans (by
      pay [vol_spot (p := p) x,
        measureReal_nonneg (μ := volume) (s := spot p x)])
    unfold g
    pay [bump_wide hf w, h.coord (x - up w) i]
  have he : echo (f - g) I i x = echo f I i x - echo g I i x := by
    simp_rw [echo_eq, Pi.sub_apply, sub_mul, integral_sub (hm F) (hm G)]
  rw [he, sub_right_comm]
  pay [h1, h2]

variable {P : R3 → Pair} (hp : ContDiff ℝ ∞ P) (hd : ∀ x, 0 < (P x).D)

private def joint (p : Cell) (I : R3 → R3) (P : R3 → Pair) (i : Fin 3) (w : R2) (x : R3) :=
  (P x).green (fine p) (wide p) w * I (x - up w) i

private lemma germ (P : R3 → Pair) (i x) :
    (fun y => echo ((P y).green (fine p) (wide p)) I i y) =ᶠ[𝓝 x]
      fun y => ∫ w in spot p x, joint p I P i w y :=
  eventually_of_mem (Metric.closedBall_mem_nhds x zero_lt_one) fun _ hy =>
    h.echo_spot _ _ x (mem_closedBall.mp hy)

include hp hd

private lemma smooth_joint (i) :
    ContDiff ℝ ∞ (Function.uncurry (joint p I P i)) := by
  have hpre : ContDiff ℝ ∞ (fun v : R2 × R3 => (P v.2, v.1)) :=
    (hp.comp contDiff_snd).prodMk contDiff_fst
  have hK : ContDiff ℝ ∞ (fun v : R2 × R3 =>
      (P v.2).green (fine p) (wide p) v.1) :=
    contDiff_iff_contDiffAt.mpr fun v => by
      have hm := Pair.smooth_joint_green (fine p) (wide p) (P v.2, v.1) (hd v.2)
      have hr := hm.comp v (f := fun v => (P v.2, v.1)) hpre.contDiffAt
      exact hr
  have hI := (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).contDiff.comp
    (h.smooth.comp (contDiff_snd.sub (up.contDiff.comp contDiff_fst)))
  exact hK.mul hI

lemma smooth_echo (i) :
    ContDiff ℝ ∞ (fun y => echo ((P y).green (fine p) (wide p)) I i y) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  refine ContDiffAt.congr_of_eventuallyEq ?_ (h.germ P i x)
  exact SpatialContDiffOn.integral_contDiffAt
    (hf := (cxOn_of_contDiff (h.smooth_joint hp hd i))) _ le_rfl
    (isCompact_closedBall ..) univ_mem

lemma jet_echo [Cash p] (i) {x}
    (hj : JetBoundAt 6 1 (res p) P x (cap p)) (hf : (P x).Fit (cap p)) :
    JetBoundAt 6 1 (scale p) (fun y => echo ((P y).green (fine p) (wide p)) I i y) x (cap p ^ 9) := by
  refine JetBoundAt.congr ?_ (h.germ P i x)
  refine (SpatialContDiffOn.jetAt_integral_const
    (hf := (cxOn_of_contDiff ((h.smooth_joint hp hd i).of_le (nat_le_infty _))))
    (U := spot p x) (C := cap p ^ 6 * cap p) _ (isCompact_closedBall ..) univ_mem ?_).weaken ?_
  · intro w _
    have hs : JetBoundAt 6 1 (scale p) (fun y => I (y - up w)) x (cap p) := by
      simp only [←neg_add_eq_sub]
      exact ((h.jet _ (mem_univ _)).shift).shrink (by pay)
    exact (green_jet hj hf w).mul (hs.coord i)
  · pay [vol_spot (p := p) x, measureReal_nonneg (μ := volume) (s := spot p x)]

omit hp hd in
lemma echo_far [Cash p] {x : R3} {r : Pair}
    (hf : |x 2| ≤ rim p → r.Fit (cap p)) (hx : x ∉ band p) (i) :
    echo (r.green (fine p) (wide p)) I i x = 0 := by
  rw [echo_eq]
  have hk (w) : (r.green (fine p) (wide p) w) * I (x - up w) i = 0 := by
    by_contra hw
    have hl := h.inside (right_ne_zero_of_mul hw)
    have hs : (x - up w) 2 = x 2 := sub_zero _
    have hz : |x 2| ≤ rim p := hs ▸ (PiLp.norm_apply_le _ 2).trans hl
    have hb := green_far (hf hz) (left_ne_zero_of_mul hw)
    exact hx ⟨by pay [hl, hb, norm_up w, norm_le_norm_sub_add x (up w)], hz⟩
  simp_rw [hk, integral_zero]

end Drum

/-! ## Impulse of the canonical source

Supply a smooth compact cell impulse with the jet bounds
used in the pressure calculation.
-/

lemma Shape.drum [ImpulseTheory] {p : Cell} [Cash p] {W}
    (h : Shape p.N W) :
    ∃ I, Drum p I ∧ curl I = W := by
  have hs := (subset_tsupport W).trans h.support
  have hs' : 0 < spanN p.N := by pay
  obtain ⟨I, hI⟩ := exists_impulse hs'
    (h.smooth.of_le (by decide)) h.sol hs (fun x => (h.jet x trivial).norm_le)
  refine ⟨I, ⟨?_, hI.support, ?_⟩, hI.curl_eq⟩
  · have herr : ContDiff ℝ ∞ (I - biotSavart (spanN p.N) W) :=
      contDiff_infty.mpr fun k => (hI.jetNorm_correction k).contDiff
    simpa using herr.add (contDiff_biotSavart h.smooth (.inl hs'))
  · have hlow := (hI.jetNorm_correction 6).lower 1
    rw [← sub_add_cancel I (biotSavart (spanN p.N) W)]
    refine ((hlow.shrink ?_).add (JetBoundOn.biotSavart h.jet hs')).weaken ?_
    · push_cast; pay [Cash.drum (p := p), impulseC_pos]
    · pay [Cash.drum (p := p)]

end VorticityPreparation.LocalizedVorticity.Quad

end

end OAI.MathematicalPhysics.NavierStokes
