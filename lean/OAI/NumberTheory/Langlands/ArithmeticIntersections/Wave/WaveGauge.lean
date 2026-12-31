module

public import OAI.NumberTheory.Langlands.DistributionDefs
public import OAI.NumberTheory.Langlands.FiniteOffOne
public import OAI.NumberTheory.Langlands.TimeGroup
import OAI.LieTheory.Langlands.Jet
import OAI.NumberTheory.Langlands.LieAlg.LieExp
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.NumberTheory.Langlands.Distribution
import OAI.NumberTheory.Langlands.LieAlg.LieProd

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave

open LieTheory.Langlands

/-! Second differences in one-parameter directions. -/

@[expose] public section

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Symmetric second difference. -/
def second (f : G → ℂ) (g : G) : ℂ := f g + f g⁻¹ - 2 * f 1

def quad (f : G → ℂ) (g : G) (X : LieAlg G) : ℂ :=
  leftJet 2 f g (fun _ => X)

lemma quad_smul (f : G → ℂ) (g : G) (r : ℝ) (X : LieAlg G) :
    quad f g (r • X) = r ^ 2 • quad f g X := by
  simpa [quad] using
    (leftJet 2 f g).map_smul_univ (fun _ => r) (fun _ => X)

variable [IsMatrixLie G] {f : G → ℂ}
open LieAlg

private lemma iteratedDeriv_exp (hf : Smooth f) (X : LieAlg G) (t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ => f (exp (s • X))) t = quad f (exp (t • X)) X := by
  let L : ℝ →L[ℝ] LieAlg G := .toSpanSingleton ℝ X
  rw [iteratedDeriv_eq_iteratedFDeriv, ← add_zero t, ← iteratedFDeriv_comp_add_left]
  simp_rw [exp_add_smul]
  change iteratedFDeriv ℝ 2 ((fun Y => f (exp (t • X) * exp Y)) ∘ L) 0 _ = _
  rw [L.iteratedFDeriv_comp_right (hf _) _ (by decide)]
  simp [L, quad, leftJet]

private lemma ic {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) (t : ℝ) :
    ∫ s in (0 : ℝ)..1, deriv p (t + s) = p (t + 1) - p t := by
  have d := hp.continuous_deriv (by simp)
  rw [intervalIntegral.integral_comp_add_left, add_zero]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => (hp.differentiable (by simp) s).hasDerivAt) (d.intervalIntegrable _ _)

private lemma ic2 {p : ℝ → ℂ} (hp : ContDiff ℝ ∞ p) :
    ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, iteratedDeriv 2 p ((-1 + t) + s)
      = p 1 + p (-1) - 2 * p 0 := by
  have hd : ContDiff ℝ ∞ (deriv p) := ((contDiff_infty_iff_deriv.mp hp).2)
  simp_rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, ic hd,
    show ∀ t : ℝ, -1 + t + 1 = 0 + t from fun _ => by ring]
  have hi (a : ℝ) : IntervalIntegrable (fun t => deriv p (a + t)) volume 0 1 :=
    (hd.continuous.comp' (by fun_prop)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hi 0) (hi (-1)), ic hp, ic hp, zero_add, neg_add_cancel]
  ring

/- Double integral of the Hessian on the parallelogram in the one-parameter subgroup.
With X=Y this gives the second difference by two applications of FTC; separating
the point (Y) and Hessian direction (X) lets us divide out the squared step size.
Compact parameter integrals, so continuity is automatic. -/
private def avg (f : G → ℂ) (Y X : LieAlg G) : ℂ :=
  ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, quad f (exp (((-1 + t) + s) • Y)) X

private lemma avg_eq (hf : Smooth f) (X : LieAlg G) :
    second f (exp X) = avg f X X := by
  have hp : ContDiff ℝ ∞ (fun s : ℝ => f (exp (s • X))) := by
    simpa [Function.comp_def] using (hf 1).comp (contDiff_id.smul (contDiff_const (c := X)))
  have e := ic2 hp
  simp_rw [iteratedDeriv_exp hf] at e
  simpa [exp_neg, avg, second] using e.symm

lemma continuous_quad (hf : Smooth f) :
    Continuous (fun p : G × LieAlg G => quad f p.1 p.2) := by
  unfold quad
  exact ((hf.continuous_leftJet (i := 2) (by decide)).comp continuous_fst).eval
    (continuous_pi (fun _ => continuous_snd))

lemma continuous_second_div (hf : Smooth f) :
    ∃ q : ℝ × LieAlg G → ℂ, Continuous q ∧
      (∀ X, q (0, X) = quad f 1 X) ∧
      ∀ r X, second f (exp (r • X)) = r ^ 2 • q (r, X) := by
  refine ⟨fun p => avg f (p.1 • p.2) p.2, ?_, ?_, ?_⟩
  · apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    have hd : Continuous (fun p : ((ℝ × LieAlg G) × ℝ) × ℝ =>
        ((-1 + p.1.2 + p.2) • (p.1.1.1 • p.1.1.2))) := by fun_prop
    have h := (continuous_quad hf).comp
      ((continuous_exp.comp hd).prodMk continuous_fst.fst.snd)
    exact h
  · simp [avg]
  · intros
    rw [avg_eq hf]
    simp_rw [avg, quad_smul, intervalIntegral.integral_smul]

lemma second_exp_bound (hf : IsGroupTest f) (X : LieAlg G) :
    ‖second f (exp X)‖ ≤ smoothNorm 2 f * ‖X‖ ^ 2 := by
  have step {p : ℝ → ℂ} {C : ℝ} (h : ∀ t, ‖p t‖ ≤ C) :
      ‖∫ t in (0 : ℝ)..1, p t‖ ≤ C := by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (fun t _ => h t)
  rw [avg_eq hf.smooth]
  refine step (fun t => step (fun s => ?_))
  refine ((leftJet _ f _).le_opNorm _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right
    (norm_leftJet_le_smoothNorm (hf.smooth.isC 2) hf.hasCompactSupport le_rfl _) (sq_nonneg _)

end

/-! Continuous gauge dominating squared distance at identity. -/

@[expose] public section

variable {G : Type*} [Group G] [TopologicalSpace G]

/- Our gauge a vanishes at 1 only, stays bounded below away from 1, bounds
‖log‖² up to a constant locally, and respects conjugation/inversion. -/
structure Gauge (a : G → ℝ) : Prop where
  nonneg (g) : 0 ≤ a g
  zero : a 1 = 0
  continuous : Continuous a
  central (k g) : a (k * g * k⁻¹) = a g
  inv (g) : a g⁻¹ = a g
  lower {U} : U ∈ 𝓝 (1 : G) → ∃ r > 0, ∀ g ∉ U, r ≤ a g
  log_le : ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in 𝓝 (1 : G), ‖LieAlg.log g‖ ^ 2 ≤ C * a g

namespace Gauge
variable [IsMatrixLie G] {a : G → ℝ}

lemma pos (ha : Gauge a) {g : G} (hg : g ≠ 1) : 0 < a g := by
  obtain ⟨r, hr, h⟩ := ha.lower (compl_singleton_mem_nhds hg.symm)
  exact hr.trans_le (h g (by simp))

/- Second difference controlled by the gauge times an order-two norm, globally:
`second_exp_bound` near 1 and a sup bound elsewhere. -/
lemma bound (ha : Gauge a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃f⦄, IsGroupTest f → ∀ g,
      ‖second f g‖ ≤ smoothNorm 2 f * (C * a g) := by
  obtain ⟨D, hD, h⟩ := ha.log_le
  obtain ⟨r, hr, hl⟩ := ha.lower (h.and LieAlg.eventually_exp_log)
  refine ⟨max D (4 / r), by positivity, ?_⟩
  intro f hf g
  by_cases hc : r ≤ a g
  · calc
      _ ≤ smoothNorm 2 f * 4 := by
        apply (norm_sub_le _ _).trans
        apply (add_le_add (norm_add_le _ _) le_rfl).trans
        rw [norm_mul]
        norm_num
        have b := norm_le_smoothNorm (hf.smooth.isC 2) hf.hasCompactSupport
        linarith [b g, b g⁻¹, b 1]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((div_mul_cancel₀ (4 : ℝ) hr.ne').symm.le.trans
          (mul_le_mul (le_max_right _ _) hc hr.le (by positivity)))
        (smoothNorm_nonneg _ _)
  · obtain ⟨bx, hx⟩ := not_not.mp (mt (hl g) hc)
    have b := second_exp_bound hf (LieAlg.log g)
    rw [hx] at b
    exact b.trans (mul_le_mul_of_nonneg_left
      (bx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (ha.nonneg g)))
      (smoothNorm_nonneg _ _))

variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G}

lemma integrable_second (ha : Gauge a) (hi : Integrable a μ) {f} (hf : IsGroupTest f) :
    Integrable (second f) μ := by
  obtain ⟨C, _, b⟩ := ha.bound
  have cont : Continuous (second f) :=
    (hf.continuous.add (hf.continuous.comp continuous_inv)).sub continuous_const
  exact ((hi.const_mul C).const_mul _).mono' cont.aestronglyMeasurable (.of_forall (b hf))

lemma finite (ha : Gauge a) (hi : ∀ ⦃K⦄, IsCompact K → IntegrableOn a K μ) (hz : μ {1} = 0) :
    FiniteOffOne μ := by
  refine ⟨hz, ?_⟩
  intro K hk hn
  obtain ⟨r, hr, h⟩ := ha.lower (hk.isClosed.isOpen_compl.mem_nhds hn)
  have hc : IntegrableOn (fun _ => r) K μ :=
    (hi hk).mono' aestronglyMeasurable_const <|
      (ae_restrict_mem hk.measurableSet).mono fun g hg =>
        (Real.norm_of_nonneg hr.le).le.trans (h g (not_not.mpr hg))
  exact ((integrableOn_const_iff).mp hc).resolve_left (by simpa using hr.ne')

lemma integrable_log (ha : Gauge a) (hi : ∀ ⦃K⦄, IsCompact K → IntegrableOn a K μ) :
    ∃ U ∈ 𝓝 (1 : G), IntegrableOn (fun g => ‖LieAlg.log g‖ ^ 2) U μ := by
  obtain ⟨C, _, h⟩ := ha.log_le
  obtain ⟨K, hn, hs, hk⟩ := local_compact_nhds (h.and LieAlg.eventually_continuousAt_log)
  refine ⟨K, hn, ((hi hk).const_mul C).mono' ?_ ?_⟩
  · have cont : ContinuousOn LieAlg.log K := fun g hg => (hs hg).2.continuousWithinAt
    exact (cont.norm.pow 2).aestronglyMeasurable hk.measurableSet
  · filter_upwards [ae_restrict_mem hk.measurableSet] with g hg
    exact (Real.norm_of_nonneg (sq_nonneg _)).le.trans (hs hg).1

end Gauge

end

/-! Extending a gauge to the product with time. -/

@[expose] public section

variable {G : Type*} [Group G] [TopologicalSpace G]

def extend (a : G → ℝ) (z : TimeGroup G) : ℝ := z.1.toAdd ^ 2 + a z.2

open LieAlg

variable [IsMatrixLie G]

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma log_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 (1 : TimeGroup G),
      ‖log z‖ ≤ C * max |z.1.toAdd| ‖log z.2‖ := by
  let e := prodEquiv (Multiplicative ℝ) G
  let L : (ℝ × LieAlg G) →L[ℝ] LieAlg (TimeGroup G) :=
    (e.symm.toLinearEquiv.toLinearMap.comp
      (equivReal.symm.toLinearEquiv.toLinearMap.prodMap LinearMap.id)).toContinuousLinearMap
  have expL (t) (X) : exp (L (t, X)) = (.ofAdd t, exp X) := by
    change exp (e.symm (equivReal.symm t, X)) = _
    rw [exp_prod, e.apply_symm_apply]
    simp [exp_real]
  have tl : Tendsto (fun z : TimeGroup G => L (z.1.toAdd, log z.2)) (𝓝 1) (𝓝 0) := by
    rw [← L.map_zero]
    exact Tendsto.comp (L.continuous.continuousAt (x := 0))
      ((show Continuous (fun z : TimeGroup G => z.1.toAdd) from
          continuous_fst).continuousAt.prodMk_nhds
        (tendsto_log.comp (continuous_snd.continuousAt (x := (1 : TimeGroup G)))))
  refine ⟨‖L‖ + 1, by positivity, ?_⟩
  filter_upwards [tl.eventually eventually_log_exp,
    (continuous_snd.continuousAt (x := (1 : TimeGroup G))).eventually eventually_exp_log]
      with z hz ez
  rw [expL, ez] at hz
  change log z = _ at hz
  rw [hz]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (norm_nonneg _))

lemma Gauge.extend {a : G → ℝ} (ha : Gauge a) : Gauge (extend a) := by
  have ct : Continuous (fun z : TimeGroup G => z.1.toAdd) := continuous_fst
  constructor
  · exact fun z => add_nonneg (sq_nonneg _) (ha.nonneg _)
  · simp [Wave.extend, ha.zero]
  · exact (ct.pow 2).add (ha.continuous.comp continuous_snd)
  · intros; simp [Wave.extend, ha.central]
  · intros; simp [Wave.extend, ha.inv]
  · intro U hu
    obtain ⟨V, v, W, w, s⟩ := mem_nhds_prod_iff.mp hu
    obtain ⟨r, p, l⟩ := ha.lower w
    obtain ⟨d, q, h⟩ := Metric.mem_nhds_iff.mp (show V ∈ 𝓝 (0 : ℝ) from v)
    refine ⟨min (d ^ 2) r, by positivity, ?_⟩
    intro z hz
    by_cases e : z.2 ∈ W
    · apply (min_le_left ..).trans
      apply le_add_of_le_of_nonneg _ (ha.nonneg _)
      rw [← sq_abs z.1.toAdd]
      apply pow_le_pow_left₀ q.le
      by_contra! n
      have b : z.1.toAdd ∈ Metric.ball (0 : ℝ) d := by simpa [Metric.mem_ball]
      exact hz (s ⟨h b, e⟩)
    · exact (min_le_right ..).trans ((l _ e).trans (le_add_of_nonneg_left (sq_nonneg _)))
  · obtain ⟨C, p, l⟩ := ha.log_le
    obtain ⟨D, q, m⟩ := log_bound (G := G)
    refine ⟨D ^ 2 * (1 + C), by positivity, ?_⟩
    filter_upwards [m, (continuous_snd.continuousAt (x := (1 : TimeGroup G))).eventually l]
      with z hz ez
    apply (pow_le_pow_left₀ (norm_nonneg _) hz 2).trans
    rw [mul_pow, mul_assoc, Wave.extend]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have s := sq_nonneg z.1.toAdd
    have n := ha.nonneg z.2
    have c := mul_nonneg p.le s
    rcases max_choice |z.1.toAdd| ‖log z.2‖ with e|e
    · rw [e, sq_abs]; linarith [mul_nonneg p.le n]
    · rw [e]; exact ez.trans (by linarith)

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Wave
