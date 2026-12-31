module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Mist
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss.Cloud
public import OAI.Geometry.Langlands.RelativeDisplacement
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
Lift Gaussian-displacement drawing to the metric ultrapower, landing in
the tight BT ultrapower.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss

open Geometry.Langlands Probability.Langlands

open _root_.Filter Topology MeasureTheory ProbabilityTheory BT

/-- Centered Gaussian with radius (standard deviation) |s|. -/
abbrev bell (s : ℝ) : Measure ℝ := gaussianReal 0 (s^2).toNNReal

lemma bell_sq (s : ℝ) : ∫ t, t^2 ∂bell s = s^2 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := (s^2).toNNReal)
  rw [Real.coe_toNNReal _ (sq_nonneg s),
    variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at h
  simpa using h

lemma bell_id (s : ℝ) : Integrable id (bell s) :=
  (memLp_id_gaussianReal 1).integrable (by simp)

lemma bell_scale (s : ℝ) : (bell 1).map (s * ·) = bell s := by
  unfold bell
  rw [gaussianReal_map_const_mul, mul_zero, one_pow, Real.toNNReal_one, mul_one]
  congr 1
  ext; simp [max_eq_left (sq_nonneg s)]

lemma bell_call (t : ℝ) : Continuous (fun s => callPayoff (bell s) t) := by
  have e s : callPayoff (bell s) t = ∫ x, max (s*x-t) 0 ∂bell 1 := by
    conv_lhs => rw [← bell_scale s, callPayoff]
    exact integral_map (by fun_prop) (by fun_prop)
  simp_rw [e]
  rw [continuous_iff_continuousAt]
  intro s
  apply continuousAt_of_dominated (bound := fun x => (|s|+1)*|x| + |t|)
  · exact .of_forall (by intro; fun_prop)
  · filter_upwards [continuous_abs.continuousAt (x := s) |>.eventually
      (gt_mem_nhds (lt_add_one |s|))] with r hr
    refine .of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right ..)]
    refine max_le ?_ (by positivity)
    calc
      _ ≤ |r*x| + |t| := (le_abs_self _).trans (abs_sub _ _)
      _ ≤ _ := by rw [abs_mul]; gcongr
  · exact ((bell_id 1).abs.const_mul _).add (integrable_const _)
  · exact .of_forall (by intro; fun_prop)

variable {I : Type*} {U : Ultrafilter I}
variable {Y : Type*} [Lattice Y] [Ranked Y] [BT Y] [MetricSpace Y] [BTMetric Y]

lemma dist_bell {y z : Y} {d : ℝ} (hd : 0 ≤ d) (h : displacement y z = bell d) :
    dist y z = d := by
  refine (sq_eq_sq₀ dist_nonneg hd).mp ?_
  rw [dist_eq_d₂, ← integral_sq_displacement, h, bell_sq]

variable [Zero Y] {X : Type*} [PseudoMetricSpace X] [Zero X]

structure Paint (f : X → Y) : Prop where
  zero : f 0 = 0
  bell (x x') : displacement (f x) (f x') = Gauss.bell (dist x x')

open Mist

def paint (f : X → Y) (p : Cloud U X) : Mist U Y :=
  drop U (fun i => f (p.rep i))

namespace Paint
variable {f : X → Y} (h : Paint f)
include h

lemma isometry : Isometry f :=
  Isometry.of_dist_eq fun _ _ => dist_bell dist_nonneg (h.bell ..)

/-- The drawing respects representative choices. -/
lemma rep {x : I → X} (hx : Light U x) :
    (mist U Y).Rep (fun i => f (x i)) (paint f (puff U x)) := by
  let p := puff U x
  have hp := light_rep p
  apply (rep_drop (hp.map h.isometry.lipschitzWith)).of_dist
  simpa [h.isometry.dist_eq,p] using (hp.dist hx)

lemma lift : Paint (paint (U:=U) f) where
  zero := by
    have he := h.rep (light_zero (U:=U))
    simp [h.zero] at he
    exact he.unique (mist U Y).rep_zero
  bell p q := by
    have hp := light_rep p; have hq := light_rep q
    have h1 := h.rep hp; have h2 := h.rep hq
    have h3 := hp.dist hq
    simp only [puff_rep] at h1 h2 h3
    apply displacement_eq _ _ (bell_id _)
    intro t
    have H := h2.tendsto_gap ((mist U Y).rep_shift h1 t)
    simp_rw [← callPayoff_displacement, h.bell] at H
    rw [← callPayoff_displacement]
    exact tendsto_nhds_unique (((bell_call t).tendsto _).comp h3) H

lemma strong {x : I → X} (hx : Light U x) :
    (mist U Y).Strong (fun i => f (x i)) (paint f (puff U x)) := by
  rw [(h.rep hx).strong_iff, ← h.zero, ← h.lift.zero, h.lift.isometry.dist_eq]
  simp_rw [h.isometry.dist_eq]
  simpa using hx.dist light_zero

lemma steady (x : X) :
    paint f (puff U (fun _ => x)) = Mist.fog U (f x) :=
  (h.rep (light_const x)).unique (Mist.fog_spec U (f x)).rep

end Paint
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gauss
