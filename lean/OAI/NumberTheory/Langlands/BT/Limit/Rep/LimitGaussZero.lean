module

public import OAI.NumberTheory.Langlands.BT.Limit
public import OAI.Geometry.Langlands.RelativeDisplacement
public import Mathlib.Probability.Distributions.Gaussian.Real
import OAI.Probability.Langlands.QuantileLimit

/-!
# Gaussian displacements in BT ultralimits

For two points represented weakly, the displacement laws converge
on calls and thus characteristic functions. If the laws are centered
Gaussian, the limiting law is centered Gaussian and there's no ghost
in this displacement (distance converges). Use from zero to get a
target law and strong representation.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
namespace OAI.NumberTheory.Langlands.BT.Limit.Rep

open Geometry.Langlands Probability.Langlands

variable {I : Type*} {u : Ultrafilter I}
    {X : I → Type*} [∀ i, Zero (X i)] [∀ i, MetricSpace (X i)]
    [∀ i, Lattice (X i)] [∀ i, Ranked (X i)] [∀ i, BT (X i)]
    {Y : Type*} [Zero Y] [Lattice Y] [Ranked Y] [BT Y]
    {L : Limit u X Y}
    {a b : ∀ i, X i} {x y : Y}

lemma tendsto_callPayoff_displ (ha : L.Rep a x) (hb : L.Rep b y) (t : ℝ) :
    Tendsto (fun i => callPayoff (displacement (a i) (b i)) t) u
      (𝓝 (callPayoff (displacement x y) t)) := by
  simp only [callPayoff_displacement]
  exact hb.tendsto_gap (L.rep_shift ha t)

lemma tendsto_charFun_displ (ha : L.Rep a x) (hb : L.Rep b y) (t : ℝ) :
    Tendsto (fun i => charFun (displacement (a i) (b i)) t) u
      (𝓝 (charFun (displacement x y) t)) := by
  simp only [charFun_apply_real]

  refine tendsto_integral_of_call_growth (g := fun _ => 0) (C := 1)
    (fun _ => integrable_displacement ..) (integrable_displacement ..)
    ?_ (fun t => ha.tendsto_callPayoff_displ hb t)
    (by fun_prop) continuous_const ?_ (fun _ => integrable_const _)
    (integrable_const _) ?_
  · simp only [displacement_univ]
    exact L.tendsto_mass
  · intro x
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    simp
  · simp only [integral_zero]
    exact tendsto_const_nhds

variable [MetricSpace Y] [BTMetric Y]

omit [Zero Y] in
lemma gauss_var {v : NNReal} (h : displacement x y = gaussianReal 0 v) :
    dist x y ^ 2 = v := by
  rw [dist_eq_d₂, ← integral_sq_displacement, h]
  exact (variance_of_integral_eq_zero (X := id) measurable_id.aemeasurable
    integral_id_gaussianReal).symm.trans variance_id_gaussianReal

lemma gauss_of_charFun (ha : L.Rep a x) (hb : L.Rep b y) (v : NNReal)
    (h : ∀ t, Tendsto (fun i => charFun (displacement (a i) (b i)) t) u
      (𝓝 (charFun (gaussianReal 0 v) t))) :
    displacement x y = gaussianReal 0 (dist x y ^ 2).toNNReal := by
  have e : displacement x y = gaussianReal 0 v :=
    Measure.ext_of_charFun (funext fun t => tendsto_nhds_unique (ha.tendsto_charFun_displ hb t) (h t))
  rw [gauss_var e, Real.toNNReal_coe, e]

lemma gauss_displ (ha : L.Rep a x) (hb : L.Rep b y)
    (h : ∀ᶠ i in u, displacement (a i) (b i) =
      gaussianReal 0 (dist (a i) (b i) ^ 2).toNNReal) :
    displacement x y = gaussianReal 0 (dist x y ^ 2).toNNReal ∧
      Tendsto (fun i => dist (a i) (b i)) u (𝓝 (dist x y)) := by
  obtain ⟨d, hd⟩ := ha.bounded.exists_tendsto_dist hb.bounded
  have e : displacement x y = gaussianReal 0 (d ^ 2).toNNReal := by
    apply Measure.ext_of_charFun
    funext t
    have hc : Continuous (fun r : ℝ => charFun (gaussianReal 0 (r ^ 2).toNNReal) t) := by
      simp only [charFun_gaussianReal, Real.coe_toNNReal _ (sq_nonneg _)]
      fun_prop
    apply tendsto_nhds_unique_of_eventuallyEq (ha.tendsto_charFun_displ hb t)
      ((hc.tendsto d).comp hd)
    exact h.mono fun i hi => congrArg (charFun · t) hi
  have hd0 : 0 ≤ d := ge_of_tendsto' hd fun _ => dist_nonneg
  have e' := gauss_var e
  rw [Real.coe_toNNReal _ (sq_nonneg _)] at e'
  have ed : dist x y = d := (sq_eq_sq₀ dist_nonneg hd0).mp e'
  rw [ed]
  exact ⟨e, hd⟩

lemma gauss_zero [∀ i, BTMetric (X i)] (hb : L.Rep b y)
    (h : ∀ᶠ i in u, displacement 0 (b i) =
      gaussianReal 0 (dist (b i) 0 ^ 2).toNNReal) :
    displacement 0 y = gaussianReal 0 (dist y 0 ^ 2).toNNReal ∧ L.Strong b y := by
  rw [hb.strong_iff]
  simpa only [dist_comm] using L.rep_zero.gauss_displ hb (by
    simpa only [dist_comm] using h)

end OAI.NumberTheory.Langlands.BT.Limit.Rep
