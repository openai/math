module

public import OAI.NumberTheory.BSD.C14.Signed.Transport.Image
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Measure.FiniteMeasure
import OAI.NumberTheory.BSD.C04.RLim.Strong

/-!
# Persistence of Gaussian displacement laws

Transport under ultralimiting without rescaling.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RMap
open ShaFiniteness HeckeWeil.AR Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

variable {ι : Type*} {U : Ultrafilter ι}
variable {L : ι → Type*} {K : Type*} [∀ i, RankLat (L i)] [RankLat K]
variable {r : RMap U 1 L K} {x y : ∀ i, F (L i)} {a b : F K}

lemma displ_inc (r : RMap U 1 L K) (x y) : displ (r.inc x) (r.inc y) = displ x y := by
  simpa using (r.image.embed.displ_push (Y := F K) x y)

lemma FLim.tendsto_char (ha : r.FLim x a) (hb : r.FLim y b) (t : ℝ) :
    Tendsto (fun i => charFun (displ (x i) (y i)) t) U (𝓝 (charFun (displ a b) t)) := by
  obtain ⟨a, hx, rfl⟩ := ha.to_core
  obtain ⟨b, hy, rfl⟩ := hb.to_core
  rw [displ_inc]
  have ht : @Tendsto _ (FiniteMeasure ℝ) (fun i => (⟨displ (x i) (y i), inferInstance⟩ : FiniteMeasure ℝ))
      U (𝓝 ⟨displ a b, inferInstance⟩) := by
    refine FiniteMeasure.tendsto_of_forall_integral_tendsto fun f => ?_
    simpa only [Pi.one_apply, one_mul] using! hx.tendsto_displ hy f.continuous
      (fun t => (Real.norm_eq_abs _).symm.trans_le (f.norm_coe_le_norm t))
  simp_rw [charFun_eq_integral_innerProbChar]
  exact (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp ht _

lemma FLim.gaussian (ha : r.FLim x a) (hb : r.FLim y b) {v : ι → ℝ≥0} {q : ℝ≥0}
    (hg : ∀ i, displ (x i) (y i) = gaussianReal 0 (v i)) (hv : Tendsto v U (𝓝 q)) :
    displ a b = gaussianReal 0 q := by
  refine Measure.ext_of_charFun (funext fun t => tendsto_nhds_unique (ha.tendsto_char hb t) ?_)
  simp_rw [hg, charFun_gaussianReal]
  exact (show Continuous (fun v : ℝ≥0 => Complex.exp (↑t * ↑(0:ℝ) * Complex.I -
    ↑(v:ℝ) * ↑t ^ 2 / 2)) by fun_prop).tendsto q |>.comp hv

lemma FLim_bdd {k : ι → ℝ} (r : RMap U k L K) (hx : RLim.FBdd2 U k x) :
    r.FLim x (r.flim x) := by
  have h := FLim_inc.mpr (r.core.FLim_bdd hx)
  rw [h.flim_eq]
  exact h

private lemma size_sq_eq {μ : Measure ℝ} (ha : displ 0 a = μ) :
    size a ^ 2 = ∫ t, t ^ 2 ∂μ := by
  rw [← ha, displ_second (bt_tight _) (bt_tight _), size]
  rw [dist_comm]

lemma FLim2_marginal (r : RMap U 1 L K) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hx : ∀ i, displ 0 (x i) = μ) :
    r.FLim2 x (r.flim x) ∧ displ 0 (r.flim x) = μ := by
  have ha := r.FLim_bdd (x := x)
    ⟨∫ t, t ^ 2 ∂μ, eventually_map.mpr <|
      .of_forall fun i => by rw [Pi.one_apply, one_mul, size_sq_eq (hx i)]⟩
  have hm : displ 0 (r.flim x) = μ := by
    refine Measure.ext_of_charFun (funext fun t =>
      tendsto_nhds_unique (r.FLim_zero.tendsto_char ha t) ?_)
    simp_rw [hx]
    exact tendsto_const_nhds
  refine ⟨⟨ha, ?_⟩, hm⟩
  simp_rw [size_sq_eq (hx _), Pi.one_apply, one_mul, size_sq_eq hm]
  exact tendsto_const_nhds

lemma FLim2.gaussian (ha : r.FLim2 x a) (hb : r.FLim2 y b)
    (hg : ∀ i, displ (x i) (y i) = gaussianReal 0 (dist (x i) (y i) ^ 2).toNNReal) :
    displ a b = gaussianReal 0 (dist a b ^ 2).toNNReal := by
  suffices ht : Tendsto (fun i => dist (x i) (y i) ^ 2) U (𝓝 (dist a b ^ 2)) from
    ha.toFLim.gaussian hb.toFLim hg ((show Continuous Real.toNNReal by fun_prop).tendsto _ |>.comp ht)
  obtain ⟨a, hx, rfl⟩ := ha.to_core
  obtain ⟨b, hy, rfl⟩ := hb.to_core
  rw [r.isometry_inc.dist_eq]
  simpa only [Pi.one_apply, one_mul] using hx.tendsto_dist_sq hy

end OAI.NumberTheory.BSD.RMap
