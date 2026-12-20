module
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Sorted
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Defs
import OAI.NumberTheory.BSD.RADCOM.Pressure.Hard
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Law

/-!
# Integrals in the tensor pressure formula

Estimates, and the hard upper limit.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR MeasureTheory Filter
open scoped NNReal Topology

namespace SLaw
variable (a : SLaw) {f : ℝ → ℝ} {K : ℝ≥0}


lemma lip_shift_integrable (h : LipschitzWith K f) (t : ℝ) :
    Integrable (fun z => f (t + z)) a.μ := by
  refine ((a.integrable.norm.const_mul (K : ℝ)).add (integrable_const ‖f t‖)).mono'
    ((h.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  simpa using (norm_le_norm_sub_add (f (t+z)) (f t)).trans
    (add_le_add_left (h.norm_sub_le (t+z) t) _)

lemma lip_shift_dev (h : LipschitzWith K f) (t x : ℝ) :
    |(∫ z, f (t + z) ∂a.μ) - a.mass * f (t + x)| ≤ K * a.dev x := by
  rw [mass, ← smul_eq_mul, ← integral_const,
    ← integral_sub (a.lip_shift_integrable h t) (integrable_const _), ← Real.norm_eq_abs,
    dev, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((a.dev_int x).const_mul _) (Eventually.of_forall fun z => ?_)
  simpa using h.norm_sub_le (t + z) (t + x)

lemma lip_shift_le (h : LipschitzWith K f) (m : Monotone f) (t u : ℝ) :
    ∫ z, f (t + u + z) ∂a.μ ≤ a.mass * f u + K * a.call (-t) := by
  have int := (a.call_int (-t)).const_mul (K : ℝ)
  rw [mass, ← smul_eq_mul, ← integral_const, call, ← integral_const_mul,
    ← integral_add (integrable_const _) int]
  refine integral_mono (a.lip_shift_integrable h _) ((integrable_const _).add int) fun z => ?_
  change f (t + u + z) ≤ f u + K * max (z - -t) 0
  rcases le_total (z - -t) 0 with l|l
  · rw [max_eq_right l, mul_zero, add_zero]
    exact m (by linarith)
  · have e := h.norm_sub_le (t+u+z) u
    rw [show t+u+z-u = z - -t by ring, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg l] at e
    rw [max_eq_left l]
    linarith [(abs_le.mp e).2]

end SLaw

namespace Deg
variable {L ι : Type*} [ValLat L] [OrderBot L] [LenZero L] [Fintype ι]
  {D : Deg L ℝ}

namespace Feasible
variable (h : D.Feasible) {x : L} (l : ∀ y, D.Reg y → y ≤ x)
include h

lemma integrable_P (a : SLaw) (p : Pens ι L) (t : ℝ) :
    Integrable (fun z => D.P p (t + z)) a.μ := by
  obtain ⟨_,l⟩ := h.host
  exact a.lip_shift_integrable (h.lipschitz_P p l) t

include l

lemma dev_integral_P (a : SLaw) (p : Pens ι L) (t s : ℝ) :
    |(∫ z, D.P p (t + z) ∂a.μ) - a.mass * D.P p (t + s)| ≤ len x * a.dev s := by
  simpa only [Real.coe_toNNReal _ (LenZero.nonneg x)] using
    a.lip_shift_dev (h.lipschitz_P p l) t s

lemma integral_P_le (a : SLaw) (p : Pens ι L) (t u : ℝ) :
    ∫ z, D.P p (t + u + z) ∂a.μ ≤ a.mass * D.P p u + len x * a.call (-t) := by
  simpa only [Real.coe_toNNReal _ (LenZero.nonneg x)] using
    a.lip_shift_le (h.lipschitz_P p l) (h.monotone_P p) t u

end Feasible

lemma Good.tendsto_integral_P_push [MetricSpace L] [DistRank L] [IicComplete L]
    (h : D.Good) (a : SLaw) {p : Pens ι L} (hp : p.Nonneg) (x : L) (t : ℝ) :
    Tendsto (fun w => ∫ z, D.P (p.push w x) (t + z) ∂a.μ) atTop
      (𝓝 (∫ z, (D.restrict (· ≤ x)).P p (t + z) ∂a.μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun _ => (h.feasible.integrable_P ..).aestronglyMeasurable)
    ?_ (h.feasible.integrable_P a p t)
    (Eventually.of_forall fun z => h.closedLaw.tendsto_P_push hp ⟨_,h.bot,bot_le⟩ _)
  filter_upwards [eventually_ge_atTop 0] with w hw
  refine Eventually.of_forall fun z => ?_
  rw [Real.norm_of_nonneg (h.P_nonneg ..)]
  exact h.feasible.P_push_le p hw x _

end Deg
end OAI.NumberTheory.BSD.RADCOM
