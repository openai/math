module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Integral
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Landau positivity step

We give the Laplace-integral version of Landau's argument.

* The analytic continuation of a nonnegative Laplace integral has
  to be singular at the abscissa of convergence. Otherwise a
  Taylor series converges past the abscissa and we apply monotone
  convergence (`cross`).
* We apply this to the sum over the family of exponential series,
  corrected by a polynomial to be nonnegative.
* Convergence for the sum implies convergence individually;
  so after applying arbitrary weights, the weighted
  sum of Laplace transforms is holomorphic.
* Continue the projected Cauchy series and recover a residue.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Location

open MeasureTheory ProbabilityTheory Filter Set Complex
open scoped Topology ComplexOrder

namespace Landau

/-! ## Nonnegative Laplace integrals -/

def tilt (u : ℝ → ℂ) (z : ℂ) (t : ℝ) := u t * exp (-z * t)

abbrev m : Measure ℝ := volume.restrict (Ioi 0)

def Conv (u : ℝ → ℂ) (a : ℝ) := ∀ z : ℂ, a < z.re → Integrable (tilt u z) m

def Lap (u : ℝ → ℂ) (z : ℂ) := ∫ t, tilt u z t ∂m

structure Pos (u : ℝ → ℂ) : Prop where
  meas : AEMeasurable u m
  nonneg : ∀ᵐ t ∂m, 0 ≤ u t

/- To access the moment/Taylor results for a positive transform we
regard Lap as complexMGF of the measure with density u. -/

def μ (u : ℝ → ℂ) := m.withDensity fun t => ‖u t‖₊

abbrev X (t : ℝ) := -t

variable {a b c : ℝ} {u : ℝ → ℂ}

lemma ae_pos : ∀ᵐ t ∂m, 0 < t :=
  ae_restrict_mem measurableSet_Ioi

lemma neg_ae : ∀ᵐ t ∂μ u, X t ≤ 0 :=
  (ae_pos.filter_mono (withDensity_absolutelyContinuous _ _).ae_le).mono
    fun _ ht => neg_nonpos.mpr ht.le

lemma Pos.tilt_ae (p : Pos u) (z : ℂ) :
    (fun t => ‖u t‖₊ • exp (z * X t)) =ᵐ[m] tilt u z := by
  filter_upwards [p.nonneg] with t ht
  rw [NNReal.smul_def, coe_nnnorm, real_smul, norm_of_nonneg' ht]
  simp [tilt, X]

lemma Pos.lap (p : Pos u) : Lap u = complexMGF X (μ u) := by
  ext1 z
  rw [complexMGF, μ, integral_withDensity_eq_integral_smul₀ p.meas.nnnorm]
  exact integral_congr_ae (p.tilt_ae z).symm

lemma Pos.int (p : Pos u) (z : ℂ) :
    Integrable (tilt u z) m ↔ z.re ∈ integrableExpSet X (μ u) := by
  rw [← integrable_congr (p.tilt_ae z),
    ← integrable_withDensity_iff_integrable_smul₀ p.meas.nnnorm,
    ← integrable_norm_iff (by dsimp [X]; fun_prop)]
  simp [norm_exp, integrableExpSet, μ]

lemma Pos.right (p : Pos u) (h : Conv u a) (hc : a < c) :
    c ∈ interior (integrableExpSet X (μ u)) :=
  interior_maximal (t := Ioi a)
    (fun x hx => (p.int x).mp (h x hx)) isOpen_Ioi hc

lemma Pos.analytic (p : Pos u) (h : Conv u a) {z : ℂ} (hz : a < z.re) :
    AnalyticAt ℂ (Lap u) z := by
  rw [p.lap]
  exact analyticAt_complexMGF (p.right h hz)

/-- Taylor at `c > a` converges at `b < a` ⇒ absolute convergence to the right of `b`. -/
lemma cross (p : Pos u) (h : Conv u a) (hc : a < c) (hb : b < a)
    {R : ℝ} {L : ℂ → ℂ} (he : L =ᶠ[𝓝 (c : ℂ)] Lap u)
    (ha : DifferentiableOn ℂ L (Metric.ball c R)) (hm : (b : ℂ) ∈ Metric.ball (c : ℂ) R) :
    Conv u b := by
  have hci := p.right h hc
  suffices b ∈ integrableExpSet X (μ u) by
    intro z hz
    rcases lt_or_ge a z.re with hz'|hz'
    · exact h z hz'
    · exact (p.int z).mpr (convex_integrableExpSet.ordConnected.out
        this (interior_subset hci) ⟨hz.le, hz'.trans hc.le⟩)
  let F (n : ℕ) (t : ℝ) :=
    (n.factorial : ℝ)⁻¹ * (b-c)^n * (X t ^ n * Real.exp (c * X t))
  have hF (n) : Integrable (F n) (μ u) :=
    (integrable_pow_mul_exp_of_mem_interior_integrableExpSet hci n).const_mul _
  refine (integrable_hasSum_integral_norm hF (.of_forall fun t => ?_) ?_).1
  · rw [show b * X t = (b-c)*X t + c*X t by ring, Real.exp_add]
    have hs := NormedSpace.expSeries_div_hasSum_exp ((b-c)*X t)
    rw [← Real.exp_eq_exp_ℝ] at hs
    exact (hs.mul_right _).congr_fun fun n => by dsimp [F]; rw [mul_pow]; ring
  · -- Nonnegative terms, hence the integral norms ARE the Taylor terms.
    apply summable_ofReal.mp
    refine (hasSum_taylorSeries_on_ball ha hm).summable.congr fun n => ?_
    rw [he.iteratedDeriv_eq, p.lap,
      iteratedDeriv_complexMGF (z := (c : ℂ)) hci,
      smul_eq_mul, smul_eq_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [neg_ae] with t ht
    have hpos : 0 ≤ F n t := by
      dsimp [F]
      rw [← mul_assoc, mul_assoc _ ((b-c)^n), ← mul_pow]
      have : 0 ≤ (b-c) * X t :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) ht
      positivity
    rw [Real.norm_of_nonneg hpos]
    simp [F, mul_assoc]

variable {L : ℂ → ℂ} {A : ℝ}

/-- Continuation matches with the holomorphic function on the half-plane (as punctured germs). -/
lemma continuation {Z : ℂ → ℂ}
    (hL : ∀ z : ℂ, 0 < z.re → MeromorphicAt L z)
    (hinit : ∀ z : ℂ, A < z.re → L z = Z z)
    (h : ∀ z : ℂ, a < z.re → AnalyticAt ℂ Z z) (ha : 0 ≤ a) (z : ℂ) (hz : a < z.re) :
    L =ᶠ[𝓝[≠] z] Z := by
  have hm : MeromorphicOn (L - Z) {w | a < w.re} := fun w hw =>
    (hL w (ha.trans_lt hw)).sub (h w hw).meromorphicAt
  obtain ⟨y, hy⟩ := exists_gt (max a A)
  obtain ⟨hay, hAy⟩ := max_lt_iff.mp hy
  have htop : meromorphicOrderAt (L - Z) y = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [continuous_re.continuousAt.continuousWithinAt
      (lt_mem_nhds (show A < (y : ℂ).re from hAy))] with w hw
    exact sub_eq_zero.mpr (hinit w hw)
  have ht : meromorphicOrderAt (L - Z) z = ⊤ := by
    by_contra hne
    exact hm.meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_halfSpace_re_gt a).isPreconnected hz (y := (y : ℂ)) hay hne htop
  exact (meromorphicOrderAt_eq_top_iff.mp ht).mono fun _ => sub_eq_zero.mp

/-- Landau: absence of singularities along the positive real axis
forces convergence. -/
lemma abscissa (p : Pos u)
    (hL : ∀ z : ℂ, 0 < z.re → MeromorphicAt L z)
    (hreal : ∀ x : ℝ, 0 < x → AnalyticAt ℂ L x)
    (hinit : ∀ z : ℂ, A < z.re → L z = Lap u z)
    (h : Conv u A) : Conv u 0 := by
  intro z hz
  by_contra hd
  let S := {x | Conv u x}
  let a := sInf S
  have hS : S.Nonempty := ⟨A, h⟩
  have hlo (x) (hx : Conv u x) : z.re ≤ x := not_lt.mp fun hxz => hd (hx z hxz)
  have ha : 0 < a := hz.trans_le (le_csInf hS hlo)
  have hcv : Conv u a := by
    intro w hw
    obtain ⟨x, hx, hxw⟩ := exists_lt_of_csInf_lt hS hw
    exact hx w hxw
  -- a is itself in S
  -- Taylor at c, evaluated at b.
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hreal a ha).eventually_analyticAt
  obtain ⟨c, hc, hc'⟩ := exists_between (show a < a + δ/4 by linarith)
  obtain ⟨b, hb', hb⟩ := exists_between (show a - δ/4 < a by linarith)
  apply not_lt_of_ge _ hb
  apply csInf_le (s := S) ⟨z.re, hlo⟩
  refine cross p hcv hc hb (R := δ/2) (L := L) ?_ ?_ ?_
  · exact ((hreal c (ha.trans hc)).frequently_eq_iff_eventually_eq
      (p.analytic hcv hc)).mp (continuation hL hinit
        (fun _ hw => p.analytic hcv hw) ha.le c hc).frequently
  · intro w hw
    refine (hball (Metric.ball_subset_ball' ?_ hw)).differentiableAt.differentiableWithinAt
    rw [isometry_ofReal.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hc)]
    linarith
  · rw [Metric.mem_ball, isometry_ofReal.dist_eq, Real.dist_eq, abs_lt]
    constructor <;> linarith

/-! ## Residues for a family -/

/-- A meromorphic continuation with at most simple poles. -/
def Regular (L f : ℂ → ℂ) :=
  ∀ s : ℂ, 0 < s.re → AnalyticAt ℂ (fun z => L z - f s / (z-s)) s

section

variable {f : ℂ → ℂ}

lemma Regular.mero (h : Regular L f) (s : ℂ) (hs : 0 < s.re) :
    MeromorphicAt L s := by
  let pole := fun z => f s / (z-s)
  have hp : MeromorphicAt pole s :=
    analyticAt_const.meromorphicAt.div (analyticAt_id.sub analyticAt_const).meromorphicAt
  have hr : MeromorphicAt (L - pole) s := (h s hs).meromorphicAt
  simpa using hr.add hp

lemma vanishing (h : Regular L f)
    {Z : ℂ → ℂ} (hi : ∀ z : ℂ, A < z.re → L z = Z z)
    (ha : ∀ z : ℂ, 0 < z.re → AnalyticAt ℂ Z z)
    (s : ℂ) (hs : 0 < s.re) : f s = 0 := by
  have he := continuation h.mero hi ha le_rfl s hs
  let g (z) := Z z - (L z - f s / (z-s))
  have hg : ContinuousAt g s :=
    ((ha s hs).sub (h s hs)).continuousAt
  -- Limit of (z-s) × (transform minus its regular part) = residue.
  have hlim : Tendsto (fun z => g z * (z-s)) (𝓝[≠] s) (𝓝 0) := by
    simpa using hg.continuousWithinAt (s := {s}ᶜ) |>.tendsto.mul
      ((continuousWithinAt_id.tendsto).sub_const s)
  refine tendsto_nhds_unique tendsto_const_nhds (hlim.congr' ?_)
  filter_upwards [he, self_mem_nhdsWithin] with z hz hne
  unfold g
  rw [hz, sub_sub_cancel, div_mul_cancel₀ _ (sub_ne_zero.mpr hne)]

end

/-- Nonnegative Laplace integral with meromorphic continuation and residues `f`. -/
structure Continues (u : ℝ → ℂ) (A : ℝ) (L f : ℂ → ℂ) : Prop where
  nonneg : ∀ᵐ t ∂m, 0 ≤ u t
  conv : Conv u A
  initial : ∀ z : ℂ, A < z.re → L z = Lap u z
  regular : Regular L f

namespace Continues

variable {f : ℂ → ℂ}

lemma pos (h : Continues u A L f) : Pos u := by
  obtain ⟨y, hy⟩ := exists_gt A
  refine ⟨?_, h.nonneg⟩
  have hm := (h.conv y hy).aemeasurable.div
    (show AEMeasurable (fun t : ℝ => exp (-(y : ℂ)*t)) m by fun_prop)
  exact hm.congr (.of_forall fun t => by simp [tilt, exp_ne_zero])


variable {H : Type*} [Fintype H] {U : H → ℝ → ℂ} {M F : H → ℂ → ℂ}

lemma total (h : ∀ i, Continues (U i) A (M i) (F i)) :
    Continues (fun t => ∑ i, U i t) A (fun z => ∑ i, M i z) (fun z => ∑ i, F i z) := by
  have e (z : ℂ) :
      tilt (fun t => ∑ i, U i t) z = fun t => ∑ i, tilt (U i) z t :=
    funext fun _ => Finset.sum_mul ..
  constructor
  · filter_upwards [ae_all_iff.mpr fun i => (h i).nonneg] with t ht
    exact Finset.sum_nonneg fun i _ => ht i
  · intro z hz
    rw [e]
    exact integrable_finsetSum _ fun i _ => (h i).conv z hz
  · intro z hz
    rw [Lap, e, integral_finsetSum _ (fun i _ => (h i).conv z hz)]
    exact Finset.sum_congr rfl fun i _ => (h i).initial z hz
  · intro s hs
    simp_rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.analyticAt_fun_sum _ fun i _ => (h i).regular s hs

/-- Vanishing of total residue on the positive axis implies
convergence individually on the right half-plane. -/
lemma family (h : ∀ i, Continues (U i) A (M i) (F i))
    (hreal : ∀ x : ℝ, 0 < x → ∑ i, F i x = 0)
    (i : H) : Conv (U i) 0 := by
  have ht := total h
  have hc : Conv (fun t => ∑ j, U j t) 0 := by
    refine abscissa ht.pos ht.regular.mero ?_ ht.initial ht.conv
    intro x hx
    simpa [hreal x hx] using ht.regular x hx
  intro z hz
  refine (hc z hz).mono ?_ ?_
  · exact ((h i).pos.meas.mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards [ht.nonneg, ae_all_iff.mpr fun j => (h j).nonneg] with t ht0 hu
    simp only [tilt, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← real_le_real, norm_of_nonneg' ht0, norm_of_nonneg' (hu i)]
    exact Finset.single_le_sum (fun j _ => hu j) (Finset.mem_univ i)

end Continues

/-! ## Cauchy continuation of an exponential series -/

def V (f : ℂ → ℂ) (t : ℝ) := ∑' s, f s * exp (s*t)
def J (f : ℂ → ℂ) (z : ℂ) := ∑' s, f s / (z-s)

variable {f : ℂ → ℂ}

/-- Local normal convergence, off the single possible pole term. -/
lemma J_regular (hf : Summable f)
    (hl : ∀ R : ℝ, {s | ‖s‖ ≤ R ∧ f s ≠ 0}.Finite) (s : ℂ) :
    AnalyticAt ℂ (fun z => J f z - f s / (z-s)) s := by
  classical
  have he : ∀ᶠ w in 𝓝 s, f w ≠ 0 → w = s := by
    have hm := ((hl (‖s‖+1)).sdiff (t := {s})).isClosed.isOpen_compl.mem_nhds
      (x := s) (fun h => h.2 rfl)
    filter_upwards [hm, continuous_norm.continuousAt
      (gt_mem_nhds (show ‖s‖ < ‖s‖+1 by linarith))] with w hw hw' hn
    by_contra hne
    exact hw ⟨⟨le_of_lt hw', hn⟩, hne⟩
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp he
  let D := Metric.ball s (δ/2)
  let F (w z : ℂ) := if w = s then 0 else f w / (z-w)
  have hF (w : ℂ) :
      DifferentiableOn ℂ (F w) D ∧ ∀ z ∈ D, ‖F w z‖ ≤ ‖f w‖ / (δ/2) := by
    by_cases hb : w ∈ Metric.ball s δ
    · have h : w = s ∨ f w = 0 := or_iff_not_imp_right.mpr (hd hb)
      have e : F w = fun _ => 0 := by rcases h with h|h <;> simp [F, h]
      rw [e]
      exact ⟨differentiableOn_const _, fun _ _ => by rw [norm_zero]; positivity⟩
    have hne : w ≠ s := by rintro rfl; exact hb (Metric.mem_ball_self hδ)
    simp only [F, _root_.ite_eq_right hne]
    have hd' (z) (hz : z ∈ D) : δ/2 ≤ ‖z - w‖ := by
      rw [← dist_eq_norm, dist_comm]
      linarith [Metric.mem_ball.mp hz, mt Metric.mem_ball.mpr hb, dist_triangle w z s]
    constructor
    · exact (differentiableOn_const _).div (differentiableOn_id.sub_const w)
        (fun z hz => norm_pos_iff.mp ((half_pos hδ).trans_le (hd' z hz)))
    · intro z hz
      rw [norm_div]
      gcongr
      exact hd' z hz
  have hu := hf.norm.div_const (δ/2)
  have hsum := differentiableOn_tsum_of_summable_norm hu (fun w => (hF w).1)
    Metric.isOpen_ball (fun w => (hF w).2)
  have hD : D ∈ 𝓝 s := Metric.ball_mem_nhds s (half_pos hδ)
  refine (hsum.analyticAt hD).congr ?_
  filter_upwards [hD] with z hz
  rw [eq_sub_iff_add_eq]
  symm
  have hs : Summable (fun w => F w z) := hu.of_norm_bounded fun w => (hF w).2 z hz
  refine HasSum.tsum_eq ((hs.hasSum.add (hasSum_ite_eq s _)).congr_fun fun w => ?_)
  by_cases hw : w = s <;> simp [F, hw]

variable {B : ℝ}

lemma V_sum (hf : Summable f)
    (hb : ∀ s, f s ≠ 0 → s.re ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun s => f s * exp (s*t)) (V f t) := by
  refine ((hf.norm.mul_right (Real.exp (B*t))).of_norm_bounded fun s => ?_).hasSum
  by_cases hs : f s = 0
  · simp [hs]
  simp only [norm_mul, norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  gcongr
  exact hb s hs

lemma V_lap (hf : Summable f)
    (hb : ∀ s, f s ≠ 0 → s.re ≤ B) (z : ℂ) (hz : B < z.re) :
    Integrable (tilt (V f) z) m ∧ HasSum (fun s => f s / (z-s)) (Lap (V f) z) := by
  let F (s : ℂ) (t : ℝ) := f s * exp ((s-z)*t)
  have hi (s : ℂ) : ∫ t, F s t ∂m = f s / (z-s) := by
    by_cases hs : f s = 0
    · simp [F, hs]
    unfold F
    rw [integral_const_mul, integral_exp_mul_complex_Ioi
      (by simpa using (hb s hs).trans_lt hz)]
    rw [ofReal_zero, mul_zero, exp_zero, ← neg_sub z, neg_div_neg_eq, ← mul_div_assoc, mul_one]
  simp_rw [← hi]
  refine (integrable_hasSum_integral (fun s => by unfold F; fun_prop) ?_ hf.norm
    (integrableOn_exp_mul_Ioi (sub_neg.mpr hz) 0).integrable ?_)
  · filter_upwards [ae_pos] with t ht
    refine ((V_sum hf hb ht.le).mul_right _).congr_fun fun s => ?_
    simp [F, sub_eq_add_neg, add_mul, exp_add, mul_assoc]
  · filter_upwards [ae_pos] with t ht s
    by_cases hs : f s = 0
    · simp [F, hs]
    simp only [F, norm_mul, norm_exp, mul_re, sub_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    gcongr
    exact hb s hs

lemma continues_V (hf : Summable f)
    (hl : ∀ R : ℝ, {s | ‖s‖ ≤ R ∧ f s ≠ 0}.Finite)
    (hb : ∀ s, f s ≠ 0 → s.re ≤ B)
    (pu : Pos u) (cu : Conv u 0)
    (hp : ∀ t ≥ (0 : ℝ), - u t ≤ V f t) :
    Continues (V f + u) (max B 0) (J f + Lap u) f := by
  have he (z) : tilt (V f + u) z = tilt (V f) z + tilt u z :=
    funext fun _ => add_mul ..
  constructor
  · filter_upwards [ae_pos] with t ht
    exact neg_le_iff_add_nonneg.mp (hp t ht.le)
  · intro z hz
    rw [he]
    obtain ⟨hz, hz0⟩ := max_lt_iff.mp hz
    exact (V_lap hf hb z hz).1.add (cu z hz0)
  · intro z hz
    obtain ⟨hz, hz0⟩ := max_lt_iff.mp hz
    obtain ⟨hi, hj⟩ := V_lap hf hb z hz
    rw [Lap, he, integral_add' hi (cu z hz0), Pi.add_apply, J, hj.tsum_eq]
    rfl
  · intro s hs
    simp_rw [Pi.add_apply, add_sub_right_comm]
    exact (J_regular hf hl s).add (pu.analytic cu hs)

lemma linear_error (C : ℝ) :
    ∃ u, Pos u ∧ Conv u 0 ∧
      ∀ t ≥ (0 : ℝ), - u t ≤ ((-C * (1 + t) : ℝ) : ℂ) := by
  let u (t : ℝ) : ℂ := ↑(|C| * (1 + t))
  refine ⟨u, ⟨by unfold u; fun_prop, ?_⟩, ?_, ?_⟩
  · filter_upwards [ae_pos] with t ht
    unfold u
    rw [← ofReal_zero, real_le_real]
    positivity
  · intro z hz
    have hr : (-z).re ∈ interior (integrableExpSet id m) :=
      interior_maximal (t := Iio 0)
        (fun x hx => (integrableOn_exp_mul_Ioi hx 0).integrable)
        isOpen_Iio (by simpa)
    have hn := integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet hr
    refine (((hn 0).add (hn 1)).const_mul (|C| : ℝ)).congr ?_
    refine .of_forall fun t => ?_
    simp [tilt, u]
    ring
  · intro t ht
    unfold u
    rw [← ofReal_neg, real_le_real, neg_mul, neg_le_neg_iff]
    gcongr
    exact le_abs_self _

/-- Remove the polynomial correction after reaching the half-plane. -/
lemma lap_sub {v : ℝ → ℂ} (pu : Pos u) (cu : Conv u 0)
    (p : Pos (v+u)) (c : Conv (v+u) 0) :
    Conv v 0 ∧ ∀ s : ℂ, 0 < s.re → AnalyticAt ℂ (Lap v) s := by
  have hv (z) : tilt v z = tilt (v+u) z - tilt u z := by
    ext1; simp [tilt, add_mul]
  constructor
  · intro z hz
    rw [hv]
    exact (c z hz).sub (cu z hz)
  intro s hs
  refine ((p.analytic c hs).sub (pu.analytic cu hs)).congr ?_
  filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with z hz
  rw [Pi.sub_apply, Lap, Lap, Lap, hv, integral_sub' (c z hz) (cu z hz)]

end Landau

variable {B : ℝ}
open Landau

/-- Vanishing after projection, by Landau positivity.
Each series is real and bounded below up to a linear error; the
coefficient sum over the family vanishes at positive real frequencies.
We recover a weighted residue in the right half-plane.
The inequality uses `open scoped ComplexOrder`
(also encoding real-valuedness).
-/
public theorem landau {H : Type*} [Fintype H] (f : H → ℂ → ℂ)
    (hc : ∀ h, Summable (f h))
    (hb : ∀ h s, f h s ≠ 0 → s.re ≤ B)
    (hf : ∀ R : ℝ, {s : ℂ | ‖s‖ ≤ R ∧ ∃ h, f h s ≠ 0}.Finite)
    (hr : ∀ x : ℝ, 0 < x → ∑ h, f h x = 0)
    {C : ℝ}
    (hp : ∀ h, ∀ t : ℝ, 0 ≤ t →
      ((- C * (1+t) : ℝ) : ℂ) ≤ ∑' s, f h s * exp (s*t))
    (w : H → ℂ) (k : ℂ → ℂ) (hk : ∀ z, ∑ h, w h * f h z = k z)
    (s : ℂ) (hs : 0 < s.re) : k s = 0 := by
  -- Mean then individual absolute convergence.
  obtain ⟨u, pu, cu, hu⟩ := linear_error C
  have Hc (i) := continues_V (hc i)
    (fun R => (hf R).subset fun z hz => ⟨hz.1, i, hz.2⟩)
    (hb i) pu cu (fun t ht => (hu t ht).trans (hp i t ht))
  have HL (i) := lap_sub pu cu (Hc i).pos (Continues.family Hc hr i)
  -- Continue the *projected* identity.
  have ha (z : ℂ) (hz : 0 < z.re) :
      AnalyticAt ℂ (fun y => ∑ i, w i * Lap (V (f i)) y) z :=
    Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul ((HL i).2 z hz)
  have hi (z : ℂ) (hz : B < z.re) :
      J k z = ∑ i, w i * Lap (V (f i)) z := by
    have h := hasSum_sum fun i (_ : i ∈ Finset.univ) =>
      (V_lap (hc i) (hb i) z hz).2.mul_left (w i)
    simp_rw [← mul_div_assoc, ← Finset.sum_div, hk] at h
    exact h.tsum_eq
  have hk' : Summable k := by
    have h := hasSum_sum fun i (_ : i ∈ Finset.univ) =>
      (hc i).hasSum.mul_left (w i)
    simp_rw [hk] at h
    exact h.summable
  refine vanishing (fun z _ => J_regular hk' (fun R => (hf R).subset ?_) z) hi ha s hs
  rintro z ⟨hm, hn⟩
  refine ⟨hm, ?_⟩
  by_contra! h
  exact hn (by simp [← hk, h])

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Location
