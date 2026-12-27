module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Extension
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Right
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.API
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Growth for the Hecke factors; Hadamard expansion for all Artin completions

By the (weak) Stirling estimate for the log derivative, on the right.
Integrate first horizontally from 2 on the real axis, then vertically.
This plus the strip bound from the split theta integral settles both the
lower and upper bounds for the order, and even identifies the leading term
in log-max-modulus.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
open Set Filter Topology Common MFunc

open Complex
private lemma log_norm {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) (hn : f z ≠ 0)
    {p : ℝ → ℂ} {v : ℂ} {x : ℝ} (hp : HasDerivAt p v x) (he : p x = z) :
    HasDerivAt (fun t => Real.log ‖f (p t)‖) ((logDeriv f z) * v).re x := by
  subst z
  have hd : HasDerivAt (fun t => log (f t / f (p x))) (logDeriv f (p x)) (p x) := by
    simpa [logDeriv_apply, hn] using
      (hf.hasDerivAt.div_const (f (p x))).clog (by simp [hn])
  have hr := reCLM.hasFDerivAt.comp_hasDerivAt x (hd.comp x hp)
  apply (hr.add_const (Real.log ‖f (p x)‖)).congr_of_eventuallyEq
  filter_upwards [(hf.hasDerivAt.comp x hp).continuousAt.eventually_ne hn] with t ht
  dsimp at ht ⊢
  rw [log_re, norm_div, Real.log_div (by simpa) (by simpa), sub_add_cancel]

private lemma lip {g g' : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s) {C : ℝ}
    (h : ∀ x ∈ s, HasDerivAt g (g' x) x ∧ |g' x| ≤ C) {x y} (hx : x ∈ s) (hy : y ∈ s) :
    |g y - g x| ≤ C * |y - x| :=
  hs.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (h x hx).1.hasDerivWithinAt) (fun x hx => (h x hx).2) hx hy

/-- Right-hand estimate (in both directions!). -/
private lemma right_est (A : ArtinRep ℚ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 2 ≤ z.re →
      |Real.log ‖xi A z‖ - (A.dim:ℝ)/2 * (z.re * Real.log z.re)| ≤
        C * (z.re + |z.im|) := by
  let d : ℝ := A.dim
  have hd : 0 ≤ d := Nat.cast_nonneg _
  let c := A.logConductor
  have hc : 0 ≤ c := A.logConductor_nonneg
  let L (z : ℂ) := Real.log ‖xi A z‖
  let ld := logDeriv (xi A)
  have hl {p : ℝ → ℂ} {x v} (hp : HasDerivAt p v x) (hx : 2 ≤ (p x).re) :
      HasDerivAt (fun t => L (p t)) (ld (p x) * v).re x := by
    have h0 := xi_right_ord A (le_trans (by norm_num) hx)
    exact log_norm (analyticAt h0).differentiableAt (ord_zero.mp h0) hp rfl
  obtain ⟨C,hC,hh⟩ := xi_ld_sharp
  have hb {z : ℂ} (hz : 2 ≤ z.re) :
      ‖ld z - ↑((c + d * Real.log ‖z‖)/2 : ℝ)‖ ≤ d*C := by
    have hn := norm_nonneg z
    exact hh A z hz _ (by linarith) (by linarith)
  let g (x : ℝ) := L x - d/2 * (x * Real.log x)
  let g' (x : ℝ) := (ld x).re - d/2 * (Real.log x + 1)
  let D := d*C + (c+d)/2
  have cast (x : ℝ) : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := by
    simpa using! (ofRealCLM.hasFDerivAt (x := x)).hasDerivAt
  have hg (x : ℝ) (hx : x ∈ Ici 2) : HasDerivAt g (g' x) x ∧ |g' x| ≤ D := by
    change 2 ≤ x at hx
    have hp : 0 < x := by linarith
    constructor
    · simpa [hp.ne'] using! (hl (cast x) hx).sub
        (((hasDerivAt_id' x).mul (Real.hasDerivAt_log hp.ne')).const_mul (d/2))
    · have h := (abs_re_le_norm _).trans (hb (z := x) hx)
      rw [sub_re, ofReal_re, norm_real, Real.norm_of_nonneg hp.le] at h
      dsimp [D,g']
      exact abs_le.mpr ⟨by linarith [abs_le.mp h], by linarith [abs_le.mp h]⟩
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨D + (|g 2| + 1), by positivity, fun z hz => ?_⟩
  have hhor := lip (convex_Ici _) hg self_mem_Ici hz
  let p (y : ℝ) := z.re + I*y
  have hv (y : ℝ) (_ : y ∈ univ) : HasDerivAt (fun t => L (p t)) (ld (p y) * I).re y ∧
      |(ld (p y) * I).re| ≤ D := by
    have hp : HasDerivAt p I y := by
      simpa only [mul_one] using! ((cast y).const_mul I).const_add (z.re : ℂ)
    have hpy : 2 ≤ (p y).re := by simpa [p]
    refine ⟨hl hp hpy, le_trans ?_ (show d*C ≤ D by
      unfold D; exact le_add_of_nonneg_right (by positivity))⟩
    have h := (abs_im_le_norm _).trans (hb hpy)
    rw [sub_im, ofReal_im, sub_zero] at h
    simpa using h
  have hvert := lip convex_univ hv (mem_univ 0) (mem_univ z.im)
  rw [show p z.im = z by apply Complex.ext <;> simp [p], show p 0 = (z.re : ℂ) by simp [p],
    sub_zero] at hvert
  rw [abs_of_nonneg (sub_nonneg.mpr hz)] at hhor
  refine (abs_sub_le _ (L z.re) _).trans ?_
  have ht : |g z.re| ≤ D * (z.re - 2) + |g 2| :=
    le_trans (norm_le_norm_sub_add (g z.re) (g 2)) (add_le_add_left hhor _)
  refine (add_le_add hvert ht).trans ?_
  have : |g 2| ≤ (|g 2| + 1) * (z.re + |z.im|) :=
    (le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg z.im]))
  linarith

open scoped ComplexConjugate

variable {K : Type} [Field K] [NumberField K]

/-- Both bounds giving order exactly one; in fact giving the leading
coefficient of log-max-modulus on the indicated boxes.
`(A.coind ℚ).dim` here is `[K:ℚ]`, as `A` is a line. -/
theorem xi_line_order (A : ArtinRep K) (hd : A.dim = 1) :
    let B := A.coind ℚ
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 2 ≤ R →
      Real.exp ((B.dim:ℝ)/2 * (R * Real.log R) - C * R) ≤ ‖xi B R‖ ∧
      ∀ z : ℂ, z.re ∈ Icc (1-R) R → |z.im| ≤ R →
        ‖xi B z‖ ≤ Real.exp ((B.dim:ℝ)/2 * (R * Real.log R) + C * R) := by
  intro B
  obtain ⟨C, hC, hc⟩ := right_est B
  obtain ⟨D, hD, hstrip⟩ := xi_line_strip A hd
  let E := 2*C + (D+4)
  have hE : 2*C ≤ E := le_add_of_nonneg_right (by positivity)
  refine ⟨E, by linarith, fun R hR => ?_⟩
  have hp : 0 < R := by linarith
  constructor
  · have hn := ord_zero.mp (xi_right_ord B (s := R) (by simp; linarith))
    rw [← Real.le_log_iff_exp_le (norm_pos_iff.mpr hn)]
    have h := (abs_le.mp (hc R hR)).1
    simp at h
    linarith [mul_le_mul_of_nonneg_right (show C ≤ E by linarith) hp.le]
  let M := (B.dim:ℝ)/2 * (R * Real.log R)
  have hlog : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hr (z : ℂ) (hz : 2 ≤ z.re) (hu : z.re ≤ R) (hi : |z.im| ≤ R) :
      ‖xi B z‖ ≤ Real.exp (M + E * R) := by
    have hn := ord_zero.mp (xi_right_ord B (s := z) (by linarith))
    rw [← Real.log_le_iff_le_exp (norm_pos_iff.mpr hn)]
    refine ((sub_le_iff_le_add').mp (abs_le.mp (hc z hz)).2).trans (add_le_add ?_ ?_)
    · unfold M
      have hz' : 0 < z.re := by linarith
      have : 0 ≤ Real.log z.re := Real.log_nonneg (by linarith)
      gcongr
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right hE hp.le)
      linarith [mul_le_mul_of_nonneg_left (add_le_add hu hi) hC.le]
  rintro z ⟨hl, hu⟩ hi
  rcases le_total 2 z.re with hz | hz
  · exact hr z hz hu hi
  rcases le_total z.re (-1) with hzl | hzl
  · obtain ⟨u, hu', he⟩ := xi_fe B
    have eq : ‖xi B (1 - conj z)‖ = ‖xi B z‖ := by
      rw [← norm_conj, ← reflected_apply, he, const_mul_apply, norm_mul, hu', one_mul]
    rw [← eq]
    exact hr _ (by simp; linarith) (by simp; linarith) (by simpa)
  refine (hstrip z ⟨hzl, hz⟩).trans ?_
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul hD.ne' (by positivity),
    Real.log_pow]
  have hM : 0 ≤ M := by unfold M; positivity
  apply le_add_of_nonneg_of_le hM
  have hre : |z.re| ≤ R := abs_le.mpr ⟨by linarith, hu⟩
  have hn : Real.log (1 + ‖z‖) ≤ R + R := by
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [add_sub_cancel_left]
    exact (norm_le_abs_re_add_abs_im z).trans (add_le_add hre hi)
  unfold E
  push_cast
  linarith [Real.log_le_sub_one_of_pos hD,
    mul_le_mul_of_nonneg_left hR hD.le, mul_nonneg hC.le hp.le]

private lemma eventual_growth (d C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R in atTop, d * (2*R * Real.log (2*R)) + C * (2*R) ≤ δ * R^2 := by
  have ht := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hm : Tendsto (fun R : ℝ => 2*R) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have hl : Tendsto (fun R : ℝ => d * (Real.log (2*R) / (2*R)) + C / (2*R)) atTop (𝓝 0) := by
    simpa using ((ht.comp hm).const_mul d).add (hm.const_div_atTop C)
  filter_upwards [eventually_gt_atTop 0,
    hl.eventually (ge_mem_nhds (show 0 < δ/4 by positivity))] with R hR hl'
  rw [← mul_div_assoc, ← add_div, div_le_iff₀ (by positivity)] at hl'
  linarith [mul_le_mul_of_nonneg_right hl' hR.le]

private lemma xi_sub (A : ArtinRep K) (hd : A.dim = 1) :
    Subquadratic (xi (A.coind ℚ)) := by
  obtain ⟨C, _, h⟩ := xi_line_order A hd
  intro δ hδ
  filter_upwards [eventually_ge_atTop 1, eventual_growth ((A.coind ℚ).dim/2) C hδ]
    with R hR hb z hz
  refine ((h (2*R) (by linarith)).2 z ?_ ?_).trans (Real.exp_le_exp.mpr hb)
  · obtain ⟨_, _⟩ := abs_le.mp (abs_re_le_norm z)
    exact ⟨by linarith, by linarith⟩
  · linarith [abs_im_le_norm z]

theorem xi_line_growth (A : ArtinRep K) (hd : A.dim = 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, ‖xi (A.coind ℚ) z‖ ≤ C * Real.exp (δ * ‖z‖^2) := by
  obtain ⟨R, h⟩ := eventually_atTop.1 (xi_sub A hd δ hδ)
  have hc : Continuous (xi (A.coind ℚ)) := continuous_iff_continuousAt.mpr fun z =>
    (ord_nonneg.mp (xi_line_nonneg A hd z)).continuousAt
  obtain ⟨C, hC⟩ := (isCompact_closedBall 0 R).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 1, by positivity, fun z => ?_⟩
  rcases le_total R ‖z‖ with hz | hz
  · exact (h _ hz _ rfl).trans (le_mul_of_one_le_left (by positivity) (le_max_right ..))
  exact ((hC z (by simpa)).trans (le_max_left ..)).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))

open ArtinRep

private theorem xi_line_had (A : ArtinRep K) (hd : A.dim = 1) : (xi (A.coind ℚ)).Had := by
  refine Had.of_subquadratic (xi_line_nonneg A hd) (xi_outside _ (by simp [InStrip])) ?_ ?_
  · intro z h
    have hs := xi_inStrip _ h
    exact ⟨hs.1.le, hs.2.le⟩
  exact xi_sub A hd

theorem xi_had (A : ArtinRep ℚ) : (xi A).Had := by
  obtain ⟨n, B, c, hd, h⟩ := brauer A
  rw [xi_combo h]
  exact Had.prod _ _ (fun i _ => (xi_line_had _ (hd i)).zpow _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
