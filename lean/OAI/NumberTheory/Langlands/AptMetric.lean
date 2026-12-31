module

public import OAI.NumberTheory.Langlands.TwoPointApartments
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Apartment distances and continuity
-/

public section

open MeasureTheory Filter Topology
namespace OAI.NumberTheory.Langlands

theorem Ramp.continuous_mix (f g : Ramp) (s : ℝ) :
    Continuous (fun t => f.mix g t s) := by
  change Continuous (fun t => (1 - max 0 (min t 1)) * f s + max 0 (min t 1) * g s)
  fun_prop

namespace BT

open Geometry.Langlands

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [Charted X] [MetricSpace X] [BTMetric X]
  (x y : X)

theorem dist_apt_sq (f g : Ramp) :
    dist (apt x y f) (apt x y g) ^ 2 =
      ∫ s, (f s - g s) ^ 2 ∂(displacement x y) := by
  have hc : Continuous (fun s => f s - g s) := f.continuous.sub g.continuous
  rw [dist_comm, dist_eq_d₂, ← integral_sq_displacement, displacement_apt,
    integral_map hc.measurable.aemeasurable (by fun_prop)]

theorem dist_apt_left_sq (f : Ramp) :
    dist (apt x y f) x ^ 2 = ∫ s, (f s) ^ 2 ∂(displacement x y) := by
  simpa using dist_apt_sq x y f 0

theorem tendsto_apt {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → Ramp} {g : Ramp} (h : ∀ t, Tendsto (fun i => f i t) l (𝓝 (g t))) :
    Tendsto (fun i => apt x y (f i)) l (𝓝 (apt x y g)) := by
  have hb : MemLp (fun s => |s| + (|g 0| + 1) + |g s|) 2 (displacement x y) :=
    ((memLp_displacement ..).abs.add (memLp_const _)).add (g.memLp_displacement ..).abs
  have hsq : Tendsto (fun i => dist (apt x y (f i)) (apt x y g) ^ 2) l (𝓝 0) := by
    simp only [dist_apt_sq]
    rw [← integral_zero ℝ ℝ (μ := displacement x y)]
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hb.integrable_sq ?_
    · exact .of_forall (fun i =>
        (((f i).continuous.sub g.continuous).pow 2).aestronglyMeasurable)
    · filter_upwards [(h 0).abs.eventually (gt_mem_nhds (lt_add_one _))] with i hi
      refine .of_forall (fun s => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      apply sq_le_sq.mpr
      exact (abs_sub _ _).trans ((add_le_add
        (((f i).abs_le s).trans (add_le_add le_rfl hi.le)) le_rfl).trans (le_abs_self _))
    · exact .of_forall (fun s => by simpa using ((h s).sub_const (g s)).pow 2)
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [Real.sqrt_sq dist_nonneg] using hsq.sqrt

theorem continuous_apt_mix (f g : Ramp) :
    Continuous (fun t => apt x y (f.mix g t)) :=
  continuous_iff_continuousAt.mpr (fun t =>
    tendsto_apt x y (fun s => (f.continuous_mix g s).tendsto t))

theorem dist_apt_mix_sq (f g k : Ramp) {t : ℝ} (h : 0 ≤ t) (h' : t ≤ 1) :
    dist (apt x y (f.mix g t)) (apt x y k) ^ 2 =
      (1 - t) * dist (apt x y f) (apt x y k) ^ 2 +
      t * dist (apt x y g) (apt x y k) ^ 2 -
      t * (1 - t) * dist (apt x y f) (apt x y g) ^ 2 := by
  have hi (p q : Ramp) (c : ℝ) :
      Integrable (fun s => c * (p s - q s) ^ 2) (displacement x y) :=
    ((p.memLp_displacement x y).sub (q.memLp_displacement ..)).integrable_sq.const_mul c
  simp only [dist_apt_sq]
  rw [← integral_const_mul, ← integral_const_mul t, ← integral_const_mul (t * (1 - t)),
    ← integral_add (hi ..) (hi ..), ← integral_sub _ (hi ..)]
  swap
  · exact (hi f k _).add (hi g k _)
  apply integral_congr_ae
  refine .of_forall (fun s => ?_)
  dsimp
  rw [Ramp.mix_apply _ _ h h']
  ring

end BT
end OAI.NumberTheory.Langlands
