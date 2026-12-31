module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierPeriodic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.PacketBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import Mathlib.MeasureTheory.Group.Integral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Integral utilities for V.D6

Estimation through jets by integrable majorants, including the spatial
inverse-square. Also finite quadrature for the plane models,
and frequency sampling at a lattice (useful for the same and for
stress computations).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

section
namespace Stat.D.Mass
open scoped RealArith

open Ultra Set Filter MeasureTheory
open scoped Topology ContDiff FastInstances FastInstances.Normed

/-! ## Jet bounds -/

section

variable {X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]

private theorem compact_jet_integral {x : X} {f : X → Y → E} {w : Y → ℝ} {k : ℕ}
    (hs : ∃ K, IsCompact K ∧ ∀ᶠ z in 𝓝 x, ∀ y ∉ K, f z y = 0)
    (hc : ∀ y, ContDiffAt ℝ k (Function.uncurry f) (x, y))
    (hw : Integrable w μ)
    (hb : ∀ᵐ y ∂μ, jnorm k (fun z => f z y) x ≤ w y) :
    ContDiffAt ℝ k (fun z => ∫ y, f z y ∂μ) x ∧
      jnorm k (fun z => ∫ y, f z y ∂μ) x ≤ ∫ y, w y ∂μ := by
  obtain ⟨K, hK, hs⟩ := hs
  have he : (fun z => ∫ y, f z y ∂μ) =ᶠ[𝓝 x] fun z => ∫ y in K, f z y ∂μ :=
    hs.mono fun _ h => (setIntegral_eq_integral_of_forall_compl_eq_zero h).symm
  refine ⟨(contDiffAt_setIntegral_compact hK (fun y _ => hc y) (by simp)).congr_of_eventuallyEq he,
    jnorm_le_iff.mpr fun i hi => ?_⟩
  rw [(he.iteratedFDeriv ℝ i).self_of_nhds,
    iteratedFDeriv_setIntegral_compact hK (fun y _ => (hc y).of_le (by exact_mod_cast hi))]
  exact (norm_integral_le_of_norm_le hw.restrict (ae_restrict_of_ae
    (hb.mono fun _ h => (iteratedFDeriv_le_jnorm hi).trans h))).trans
      (setIntegral_le_integral hw (hb.mono fun _ h => (jnorm_nonneg ..).trans h))

/-- Jet bound for an integral with locally uniform compact support.
No size charge for this support: instead integrate a jet majorant,
which may be required to bound jets only almost everywhere. -/
public theorem allJet_integral {b : Budget} {f : Hy (X → Y → E)} {x : Hy X}
    {w : Hy (Y → ℝ)} {ok : Hy (Y → Prop)}
    (hs : Ev (∃ K, IsCompact K ∧ ∀ᶠ z in 𝓝 x, ∀ y ∉ K, f z y = 0))
    (hc : ∀ k : ℕ, ∀ y : Hy Y, Ev (ContDiffAt ℝ k (Function.uncurry f) (x, y)))
    (hw : Ev (Integrable w μ))
    (hok : Ev (∀ᵐ y ∂μ, ok y))
    (hb : ∀ y : Hy Y, Ev (ok y) → AllJetAt b (w y) (fun z => f z y) x) :
    AllJetAt b (∫ y, |w y| ∂μ) (fun z => ∫ y, f z y ∂μ) x := by
  intro k
  obtain ⟨C, hC, -, h⟩ := jetAt_uniform b ok (fun _ => k) w (fun y z => f z y)
    (fun _ => x) fun y hy => hb y hy k
  apply JetAt.of_bound (hC.mul_left (.refl _))
  have hc' : Ev (∀ y, ContDiffAt ℝ k (Function.uncurry f) (x, y)) :=
    ev_forall.mpr (hc k)
  filter_upwards [hs, hc', hw, hok, h] with i hs hc hw hok h
  rw [← integral_const_mul]
  exact compact_jet_integral hs hc (hw.abs.const_mul _) (hok.mono fun y hy => (h y hy).2)

end

/-! ## Spatial inverse-square integrability -/

@[expose] public def falloff (ξ : V 3) : ℝ := ((1 + ‖ξ‖) ^ 4)⁻¹

public theorem integrable_falloff : Integrable falloff :=
  (integrable_one_add_norm (r := 4) (by norm_num [V])).congr <|
    Eventually.of_forall fun ξ => by
      beta_reduce
      rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, falloff]

/-- A rapidly decreasing envelope times a loss allowed by the sharp symbol bound. -/
@[expose] public def envelope (k ξ : V 3) : ℝ :=
  falloff ξ * (1 + ‖ξ + k‖⁻¹) ^ 2

private def bump (ξ : V 3) : ℝ :=
  (Metric.closedBall (0 : V 3) 1).indicator (fun ξ => ‖ξ‖⁻¹ ^ 2) ξ

private theorem integrable_bump : Integrable bump := by
  have h : LocallyIntegrable (fun ξ : V 3 => ‖ξ‖⁻¹ ^ 2) := by
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 2)
      (by norm_num [V]) (by norm_num [V]) (Eventually.of_forall fun ξ => ?_)
      (Measurable.aestronglyMeasurable (by fun_prop))
    rw [Real.norm_of_nonneg (sq_nonneg _), one_mul, Real.rpow_neg (norm_nonneg _),
      Real.rpow_ofNat, inv_pow]
  exact (integrable_indicator_iff measurableSet_closedBall).mpr
    (h.integrableOn_isCompact (isCompact_closedBall ..))

private theorem major (k ξ : V 3) :
    ‖envelope k ξ‖ ≤ 4 * (falloff ξ + bump (ξ + k)) := by
  have hp : 0 ≤ falloff ξ := by unfold falloff; positivity
  have hl : falloff ξ ≤ 1 := inv_le_one_of_one_le₀
    (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
  unfold envelope bump
  rw [Real.norm_of_nonneg (by positivity)]
  by_cases h : ‖ξ + k‖ ≤ 1
  · rw [Set.indicator_of_mem (mem_closedBall_zero_iff.mpr h), mul_add]
    refine le_trans (b := falloff ξ * (4 + 4 * ‖ξ+k‖⁻¹ ^ 2))
      (mul_le_mul_of_nonneg_left ?_ hp) ?_
    · rarith [sq_nonneg (1 - ‖ξ+k‖⁻¹), sq_nonneg ‖ξ+k‖⁻¹]
    · rw [mul_add, mul_comm (falloff ξ) 4]
      exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) hl)
  · rw [Set.indicator_of_notMem (mt mem_closedBall_zero_iff.mp h), add_zero, mul_comm 4]
    refine mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl (inv_le_one_of_one_le₀ (le_of_not_ge h))) _).trans ?_) hp
    norm_num

public theorem integrable_envelope (k : V 3) : Integrable (envelope k) :=
  ((integrable_falloff.add (integrable_bump.comp_add_right k)).const_mul 4).mono'
    (Measurable.aestronglyMeasurable (by unfold envelope falloff; fun_prop))
    (Eventually.of_forall (major k))

private theorem envelope_le (k : V 3) : (∫ ξ, |envelope k ξ|)
    ≤ 4 * ((∫ ξ, falloff ξ) + ∫ ξ, bump ξ) := by
  rw [← integral_add_right_eq_self bump k,
    ← integral_add integrable_falloff (integrable_bump.comp_add_right k), ← integral_const_mul]
  exact integral_mono (integrable_envelope k).abs
    ((integrable_falloff.add (integrable_bump.comp_add_right k)).const_mul _) (major k)

public theorem envelope_bound (b : Budget) (k : Hy (V 3)) :
    (∫ ξ, |envelope k ξ|) ≲[b] 1 :=
  .trans (.of_le (.of_forall (integral_nonneg fun _ => abs_nonneg _))
    (.of_forall (envelope_le k))) (b.bound_one.mpr (b.const _))

/-! ## Quadrature -/

section

variable {X : Type*} [MetricSpace X] {K : Set X}

private theorem stencil (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (s : Finset X) (f : X → X → ℝ), (∀ t ∈ s, t ∈ K) ∧
      (∀ t, ContinuousOn (f t) K) ∧ (∀ t x, 0 ≤ f t x) ∧
      (∀ x ∈ K, ∑ t ∈ s, f t x = 1) ∧
      (∀ t x, f t x ≠ 0 → dist t x < δ) := by
  classical
  obtain ⟨T, hT, hfin, hall⟩ := hK.finite_cover_balls hδ
  let s := hfin.toFinset
  let v (t x : X) := max (δ - dist x t) 0
  let d x := ∑ t ∈ s, v t x
  have pos (x) (hx : x ∈ K) : 0 < d x := by
    obtain ⟨t, ht, h⟩ := mem_iUnion₂.mp (hall hx)
    exact Finset.sum_pos' (fun _ _ => le_max_right ..)
      ⟨t, hfin.mem_toFinset.mpr ht, lt_max_of_lt_left (sub_pos.mpr h)⟩
  refine ⟨s, fun t x => v t x / d x, fun _ h => hT (hfin.mem_toFinset.mp h), ?_, ?_, ?_, ?_⟩
  · have cv (t) : Continuous (v t) :=
      (continuous_const.sub (continuous_id.dist continuous_const)).max continuous_const
    exact fun t => (cv t).continuousOn.div
      (continuous_finsetSum s (fun t _ => cv t)).continuousOn (fun x hx => (pos x hx).ne')
  · exact fun _ _ => div_nonneg (le_max_right ..) (Finset.sum_nonneg fun _ _ => le_max_right ..)
  · intro x hx
    rw [← Finset.sum_div]
    exact div_self (pos x hx).ne'
  · intro t x h
    rw [dist_comm]
    by_contra h'
    have : v t x = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_gt h'))
    exact h (by beta_reduce; rw [this, zero_div])

variable [MeasurableSpace X] [OpensMeasurableSpace X]
  (μ : Measure X) [IsFiniteMeasureOnCompacts μ]

private theorem quadrature_unif (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) (ε : ℝ) :
    ∃ (s : Finset X) (w : X → ℝ), (∀ t ∈ s, t ∈ K) ∧ (∀ t, 0 ≤ w t) ∧
      (∑ t ∈ s, w t = μ.real K) ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        (F : X → E), ContinuousOn F K →
        (∀ x ∈ K, ∀ y ∈ K, dist x y < δ → dist (F x) (F y) ≤ ε) →
          ‖(∑ t ∈ s, w t • F t) - ∫ x in K, F x ∂μ‖ ≤ ε * μ.real K := by
  obtain ⟨s, f, hs, hc, hp, hone, hf⟩ := stencil hK hδ
  refine ⟨s, fun t => ∫ x in K, f t x ∂μ, hs, fun t => integral_nonneg (hp t), ?_, ?_⟩
  · rw [← integral_finsetSum s (fun t _ => (hc t).integrableOn_compact hK)]
    trans ∫ _ in K, (1 : ℝ) ∂μ
    · exact setIntegral_congr_fun hK.measurableSet hone
    rw [setIntegral_const, smul_eq_mul, mul_one]
  · intro E _ _ _ F hF hosc
    have hi (t) : IntegrableOn (fun x => f t x • F t) K μ :=
      ((hc t).smul continuousOn_const).integrableOn_compact hK
    simp only [← integral_smul_const]
    rw [← integral_finsetSum s (fun t _ => hi t), ← integral_sub
      (integrable_finsetSum s (fun t _ => hi t)) (hF.integrableOn_compact hK)]
    refine norm_setIntegral_le_of_norm_le_const hK.measure_lt_top fun x hx => ?_
    have he : F x = ∑ t ∈ s, f t x • F x := by rw [← Finset.sum_smul, hone x hx, one_smul]
    rw [he, ← Finset.sum_sub_distrib]
    simp only [← smul_sub]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ t ∈ s, f t x * ε := by
        refine Finset.sum_le_sum fun t ht => ?_
        rw [norm_smul, Real.norm_of_nonneg (hp _ _), ← dist_eq_norm]
        by_cases h : f t x = 0
        · rw [h, zero_mul, zero_mul]
        exact mul_le_mul_of_nonneg_left (hosc t (hs t ht) x hx (hf _ _ h)) (hp _ _)
      _ = _ := by rw [← Finset.sum_mul, hone x hx, one_mul]

/-- Positive quadrature for two integrands on a compact set, simultaneously
for a compact family in one case (e.g., shifted observations).
No bound on the number of points needed. -/
public theorem quadrature {U : Type*} [MetricSpace U] {A : Set U} {E D : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    {F : U → X → E} {G : X → D}
    (hK : IsCompact K) (hA : IsCompact A)
    (hF : ContinuousOn (Function.uncurry F) (A ×ˢ K))
    (hG : ContinuousOn G K)
    (hsF : ∀ u ∈ A, ∀ x ∉ K, F u x = 0)
    (hsG : ∀ x ∉ K, G x = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (s : Finset X) (w : X → ℝ), (∀ t ∈ s, t ∈ K) ∧ (∀ t, 0 ≤ w t) ∧
      (∑ t ∈ s, w t = μ.real K) ∧
      (∀ u ∈ A, ‖(∑ t ∈ s, w t • F u t) - ∫ x, F u x ∂μ‖ ≤ ε * μ.real K) ∧
      ‖(∑ t ∈ s, w t • G t) - ∫ x, G x ∂μ‖ ≤ ε * μ.real K := by
  obtain ⟨a, ha, hF'⟩ := Metric.uniformContinuousOn_iff.mp
    ((hA.prod hK).uniformContinuousOn_of_continuous hF) ε he
  obtain ⟨b, hb, hG'⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hG) ε he
  obtain ⟨s, w, hs, hp, heq, h⟩ := quadrature_unif μ hK (lt_min ha hb) ε
  refine ⟨s, w, hs, hp, heq, fun u hu => ?_, ?_⟩
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (hsF u hu)]
    refine h _ (hF.comp (f := fun x => (u, x)) (continuousOn_const.prodMk continuousOn_id)
      (fun _ hx => ⟨hu, hx⟩)) fun x hx y hy hd => ?_
    refine (hF' (u, x) ⟨hu, hx⟩ (u, y) ⟨hu, hy⟩ ?_).le
    rw [Prod.dist_eq, dist_self]
    exact max_lt ha (lt_min_iff.mp hd).1
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsG]
    exact h _ hG fun x hx y hy hd => (hG' x hx y hy (lt_min_iff.mp hd).2).le

end

/-! ## Moving linear frame -/

section
open SmoothBranching.Extensions
open scoped Extensions.Matrix

open scoped Matrix Matrix.Norms.Elementwise FastInstances.Elementwise
sb_fix_matrix

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem integral_frame {S : Mat 3 3} (h : 0 < S.det) (f : V 3 → E) :
    (∫ ξ, f ξ) = S.det • ∫ ξ, f (S *ᵥ ξ) := by
  have hu := S.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h.ne')
  have he : MeasurableEmbedding (Matrix.toLin' S) :=
    (S.toLinearEquiv' hu.invertible).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  change _ = S.det • ∫ ξ, f (Matrix.toLin' S ξ)
  rw [← he.integral_map, Real.map_matrix_volume_pi_eq_smul_volume_pi h.ne',
    integral_smul_measure, abs_of_pos (inv_pos.mpr h), ENNReal.toReal_ofReal (inv_pos.mpr h).le,
    smul_smul, mul_inv_cancel₀ h.ne', one_smul]

omit [NormedSpace ℝ X] [NormedSpace ℝ E] in
private theorem support_frame {x : X} {f : X → V 3 → E} {S : X → Mat 3 3}
    (h0 : S x = 1) (hc : ContinuousAt S x)
    (hs : ∃ K, IsCompact K ∧ ∀ᶠ z in 𝓝 x, ∀ y ∉ K, f z y = 0) :
    ∃ K, IsCompact K ∧ ∀ᶠ z in 𝓝 x, ∀ y ∉ K, f z (S z *ᵥ y) = 0 := by
  have hx : (S x).det ≠ 0 := by rw [h0, Matrix.det_one]; exact one_ne_zero
  have hi : ContinuousAt (fun z => (S z)⁻¹) x :=
    (contDiffAt_matrix_inv (k := 0) hx).continuousAt.comp hc
  obtain ⟨K, hK, hs⟩ := hs
  obtain ⟨U, hU, hn⟩ := exists_compact_mem_nhds (S x)⁻¹
  refine ⟨_, (hU.prod hK).image (continuous_fst.matrix_mulVec continuous_snd), ?_⟩
  have hcd : ContinuousAt (fun z => (S z).det) x :=
    (contDiff_det (k := 0)).continuous.continuousAt.comp hc
  filter_upwards [hs, hi.eventually (eventually_mem_set.mpr hn), hcd.eventually_ne hx]
    with z hs hz hd y hy
  exact hs _ fun hm => hy ⟨((S z)⁻¹, S z *ᵥ y), ⟨hz, hm⟩, by
    dsimp
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
      Matrix.one_mulVec]⟩

/-- Take jets after moving the spatial integration variable by a
linear map, with one inverse-square pole allowed. -/
public theorem allJet_integral_frame {b : Budget} {f : Hy (X → V 3 → E)} {x : Hy X}
    {k : Hy (V 3)} {S : Hy (X → Mat 3 3)}
    (hs : Ev (∃ K, IsCompact K ∧ ∀ᶠ z in 𝓝 x, ∀ y ∉ K, f z y = 0))
    (hc : ∀ n : ℕ, ∀ y : Hy (V 3), Ev (ContDiffAt ℝ n (Function.uncurry f) (x, y)))
    (h0 : Ev (S x = 1)) (hS : AllJetAt b 1 S x)
    (hb : ∀ y : Hy (V 3), Ev (y + k ≠ 0) →
      AllJetAt b (envelope k y) (fun z => f z (S z *ᵥ y)) x) :
    AllJetAt b 1 (fun z => ∫ y, f z y) x := by
  have hd : AllJetAt b 1 (fun z => (S z).det) x := hS.comp_left <|
    AllJetAt.of_compact isCompact_singleton (fun _ _ => contDiff_det.contDiffAt) h0
  have hsc : Ev (ContinuousAt S x) := (hS 0).cd.mono fun h => h.continuousAt
  have h : AllJetAt b 1 (fun z => ∫ y, f z (S z *ᵥ y)) x := by
    refine (allJet_integral ?_ ?_ (.of_forall (integrable_envelope k)) ?_
      (ok := fun y => y + k ≠ 0) hb).mono (envelope_bound b k)
    · filter_upwards [hs, h0, hsc] with i hs h0 hc using support_frame h0 hc hs
    · intro n y
      filter_upwards [hc n (S x *ᵥ y), (hS n).cd] with i hc hd
      exact hc.comp (f := fun p => (p.1, S p.1 *ᵥ p.2)) (x, y)
        (contDiffAt_fst.prodMk ((hd.comp (x, y) contDiffAt_fst).matrix_mulVec contDiffAt_snd))
    · refine .of_forall fun [_i : UIdx] => ?_
      simp only [Ne, add_eq_zero_iff_eq_neg]
      exact Measure.ae_ne _ _
  refine ((hd.smul h).mono (by simpa only [mul_one] using Budget.Bound.refl (b := b) 1)).congr ?_
  filter_upwards [(hd 0).cd, h0] with i hc h0
  have he : ∀ᶠ z in 𝓝 x, 0 < (S z).det :=
    hc.continuousAt.eventually
      (lt_mem_nhds (by beta_reduce; rw [h0, Matrix.det_one]; exact one_pos))
  exact he.mono fun z hz => integral_frame hz _

end

end Stat.D.Mass
end

/-!
## Sampling at a lattice

For passing between frequency sums and integrals, as in the spectral
density computations in V.D (e.g. D2.3–D3). We use that a periodic
function deviates little from its mean if it has small derivatives of
a high order. This applies to the periodization of a slow function.
-/

public section

open Micro Ultra
open MeasureTheory Set Filter
open scoped Topology ContDiff FastInstances

namespace Micro

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem norm_sub_le_one {x y : V n} (hx : x ∈ Icc (0 : V n) 1)
    (hy : y ∈ Icc (0 : V n) 1) : ‖x - y‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => abs_le.mpr ?_)
  exact ⟨(zero_sub 1).symm.le.trans (sub_le_sub (hx.1 i) (hy.2 i)),
    (sub_le_sub (hx.2 i) (hy.1 i)).trans (sub_zero 1).le⟩

theorem deviation {f : V n → E} (hf : Differentiable ℝ f) {C : ℝ}
    (hb : ∀ x ∈ Icc (0 : V n) 1, ‖fderiv ℝ f x‖ ≤ C) {x}
    (hx : x ∈ Icc (0 : V n) 1) :
    ‖f x - ∫ y, f y ∂tvol‖ ≤ C := by
  have hr : ∀ᵐ y ∂tvol, ‖f x - f y‖ ≤ C := by
    unfold tvol
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact ((convex_Icc _ _).norm_image_sub_le_of_norm_fderiv_le (fun y _ => hf y)
      hb hy hx).trans (mul_le_of_le_one_right ((norm_nonneg _).trans (hb x hx))
        (norm_sub_le_one hx hy))
  have h := norm_integral_le_of_norm_le_const hr
  rw [integral_sub (integrable_const _) (integrable_tvol hf.continuous)] at h
  simpa using h

theorem TPer.deviation {k : ℕ} (hk : 0 < k) {f : V n → E} (hp : TPer f)
    (hf : ContDiff ℝ k f) {C : ℝ}
    (hb : ∀ x ∈ Icc (0 : V n) 1, ‖iteratedFDeriv ℝ k f x‖ ≤ C) {x}
    (hx : x ∈ Icc (0 : V n) 1) :
    ‖f x - ∫ y, f y ∂tvol‖ ≤ C := by
  induction k generalizing E x with
  | zero => exact (hk.false).elim
  | succ k ih =>
    have h₁ : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.succ_pos _)
    refine Micro.deviation (h₁.differentiable one_ne_zero) (fun z hz => ?_) hx
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · simpa only [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] using hb z hz
    · have h := ih hk' hp.fderiv (hf.fderiv_right (by simp))
          (fun y hy => by rw [norm_iteratedFDeriv_fderiv]; exact hb y hy) hz
      simpa only [hp.integral_fderiv h₁, sub_zero] using h

theorem periodSum_deviation {k : ℕ} (hk : 0 < k)
    {f : V n → E} (hf : ContDiff ℝ k f) {R C : ℝ} (hR : 0 ≤ R)
    (hs : ∀ x, f x ≠ 0 → ‖x‖ ≤ R)
    (hb : ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C) {x}
    (hx : x ∈ Icc (0 : V n) 1) :
    ‖periodSum f x - ∫ y, f y‖ ≤ (2 * Real.pi * (R + 2) + 1)^n * C := by
  have hfc : HasCompactSupport f :=
    .of_support_subset_isCompact (isCompact_closedBall 0 R)
      (fun x hx => by simpa only [Metric.mem_closedBall, dist_zero_right] using hs x hx)
  rw [← integral_periodSum (hf.continuous.integrable_of_hasCompactSupport hfc)]
  refine (tper_periodSum f).deviation hk (contDiff_periodSum hfc hf) (fun y hy => ?_) hx
  let s := freqBall n (2 * Real.pi * (R + 2))
  have he : periodSum f =ᶠ[𝓝 y] (fun z => ∑ l ∈ s, f (z + grid l)) := by
    have : ‖y‖ ≤ 1 := by simpa using norm_sub_le_one hy (x := y) (y := 0) ⟨le_rfl, zero_le_one⟩
    filter_upwards [continuous_norm.continuousAt.eventually
      (ge_mem_nhds (this.trans_lt (by norm_num : (1 : ℝ) < 2)))] with z hz
    exact periodSum_as_sum hs hz
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_sum, Finset.sum_apply]
  · simp only [iteratedFDeriv_comp_add_right]
    refine (norm_sum_le_of_le _ (fun _ _ => hb _)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_freqBall_le (by positivity))
      ((norm_nonneg _).trans (hb 0))
  · exact fun _ _ => hf.comp (contDiff_id.add contDiff_const)

end Micro

namespace Stat

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable [Freq] {p A : Hy ℝ}

theorem periodSample {f : Hy (V n → E)}
    (hp : p ≺ₛ 1) (hne : Ev (p ≠ 0)) (hA : A ≲[poly] 1)
    (hf : Nice subpow p A f)
    (hs : ∀ ⦃x : Hy (V n)⦄, Ev (f x ≠ 0) → ‖x‖ ≲[poly] 1) :
    Tiny ‖periodSum f 0 - ∫ y, f y‖ := by
  obtain ⟨R, Rb, hR, hs⟩ := poly.uniform (fun x => f x ≠ 0) (fun x => ‖x‖) (fun _ => 1)
    (fun _ h => hs h)
  simp only [abs_norm, abs_one, mul_one] at hs
  have wt : (2 * Real.pi * (R + 2) + 1)^n * A ≲[poly] 1 := by
    have h : (2 * Real.pi * (R + 2) + 1) ≲[poly] 1 := by fgrow [Rb]
    simpa only [one_pow, mul_one] using (h.pow n).mul hA
  refine tiny_of_decay hp wt fun k => ?_
  obtain ⟨C,Cb,_,hb⟩ := subpow.uniform (fun _ => True) (fun x =>
    ‖iteratedFDeriv ℝ (k+1) f x‖) (fun _ => A * p^(k+1)) (fun x _ => (hf x).iter hne _)
  simp only [abs_norm, true_implies] at hb
  have h : Ev (‖periodSum f 0 - ∫ y, f y‖ ≤
      (2 * Real.pi * (R + 2) + 1)^n * (C * |A * p^(k+1)|)) := by
    filter_upwards [hf.cd hne (k+1), hs, hb, hR] with i hf hs hb hR
    exact periodSum_deviation (Nat.succ_pos k) hf hR.le hs hb ⟨le_rfl, zero_le_one⟩
  simp only [pow_succ] at h
  exact (Budget.Bound.of_le (.of_forall (norm_nonneg _)) h).trans (by fgrow [Cb, hp])

/-- Summing a broad frequency profile over the Fourier lattice versus
integrating. Both the function scale and its support radius may cost any
fixed power, as long as it varies slowly. -/
theorem freqSample {f : Hy (V n → E)}
    (hp : 1 ≺ₛ p) (hA : A ≲[poly] 1)
    (hf : ∀ x : Hy (V n), AllJetAt subpow A (fun y => f (x + p • y)) 0)
    (hs : ∀ ⦃x : Hy (V n)⦄, Ev (f x ≠ 0) → ‖x‖ ≲[poly] 1) :
    Tiny ‖(∑' k : Λ n, f (freq k)) - ((2 * Real.pi)^n)⁻¹ • ∫ y, f y‖ := by
  let t := 2 * Real.pi
  have ht : 0 < t := by unfold t; positivity
  have hv : Ev (0 < t) := .of_forall ht
  have hm : Nice subpow (p / t)⁻¹ A (fun y => f (t • y)) := by
    intro x
    simp only [NiceAt, inv_inv, smul_add, smul_smul, mul_div_cancel₀ _ ht.ne']
    exact hf _
  have sample := periodSample (by fgrow [hp])
    (hp.nz.mono fun h => inv_ne_zero (div_ne_zero h ht.ne')) hA hm
    (fun x hx => by
      have h := hs (x := t • x) hx
      simp only [norm_smul, Real.norm_eq_abs] at h
      fgrow [h, hv])
  refine sample.of_eq (.of_forall ?_)
  intro i
  simp only [periodSum, zero_add]
  rw [Measure.integral_comp_smul_of_nonneg volume f t (hR := ht.le),
    show Module.finrank ℝ (V n) = n by simp [V]]
  rfl

end Stat

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
