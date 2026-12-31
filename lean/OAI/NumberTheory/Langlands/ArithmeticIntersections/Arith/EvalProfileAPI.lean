module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalProfile
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# API on evaluation profiles

Three groups of facts; `TraceKit R` concerns finite windows;
`SlopeKit R` additionally their derivatives; `SlopeTensor R`
additionally the multiplicative law (the only group using extremality).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open Place Set MeasureTheory Filter
open scoped Ac ENNReal Topology

class TraceKit (R : Arith) : Prop where
  trace_mono {v : Place R} (e : Eval v) (X) : Monotone (e.trace X)
  trace_of_nonpos {v : Place R} (e : Eval v) (X) {t} : t ≤ 0 → e.trace X t = 0
  len_reduce {v : Place R} (e : Eval v) (a b X) :
    e.len (v.reduce a b X) = e.trace X (b - a)
  trace_reduce {v : Place R} (e : Eval v) (a b X t) :
    e.trace (v.reduce a b X) t = e.trace X (min t (b - a))
  trace_bundle {v : Place R} (e : Eval v) (A : R.Bundle) (t) :
    e.trace A.obj t = A.rank * max t 0
  trace_tensor_bundle {v : Place R} (e : Eval v) (A : R.Bundle) (X t) :
    e.trace (A.obj ⊗ₒ X) t = A.rank * e.trace X t
  trace_le_of_epic {v : Place R} (e : Eval v) {X Y} {f : Mor X Y} (hf : f.Epic) (t) :
    e.trace Y t ≤ e.trace X t
  trace_le_of_monic {v : Place R} (e : Eval v) {X Y} {f : Mor X Y} (hf : f.Monic) (t) :
    e.trace X t ≤ e.trace Y t
  trace_iso {v : Place R} (e : Eval v) {X Y} (i : IsoA X Y) (t) :
    e.trace X t = e.trace Y t
  trace_eq_len {v : Place R} (e : Eval v) {X t} (h : v.Killed t X) :
    e.trace X t = e.len X
  trace_ker {v : Place R} (e : Eval v) {a b} (h : a ≤ b) (X) :
    e.trace X (b - a) = e.len (v.trans a b X).ker.obj + R.rk X * (b - a)
  trace_short {v : Place R} (e : Eval v) {X Y Z} {f : Mor X Y} {g : Mor Y Z}
      (h : ShortExactA f g) (t) :
    e.trace Y t ≤ e.trace X t + e.trace Z t
  trace_short_add {v : Place R} (e : Eval v) {X Y Z} {f : Mor X Y} {g : Mor Y Z}
      (h : ShortExactA f g) {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    e.trace X s + e.trace Z t ≤ e.trace Y (s + t)
  loss_short {v : Place R} (e : Eval v) {X Y Z} {f : Mor X Y} {g : Mor Y Z}
      (h : ShortExactA f g) :
    e.loss Y = e.loss X + e.loss Z
  loss_eq_len {v : Place R} (e : Eval v) {X} (h : v.IsLocal X) :
    e.loss X = ENNReal.ofReal (e.len X)
  loss_tensor_bundle {v : Place R} (e : Eval v) (A : R.Bundle) (X) :
    e.loss (A.obj ⊗ₒ X) = ENNReal.ofReal A.rank * e.loss X

class SlopeKit (R : Arith) : Prop extends TraceKit R where
  hasDeriv_trace {v : Place R} (e : Eval v) (X) {t} (ht : 0 ≤ t) :
    HasDerivWithinAt (e.trace X) (e.slope X t) (Ioi t) t
  tendsto_trace_div {v : Place R} (e : Eval v) (X) :
    Tendsto (fun s => e.trace X s / s) (𝓝[>] 0) (𝓝 (e.slope X 0))
  continuous_trace_time {v : Place R} (e : Eval v) (X) : Continuous (e.trace X)
  slope_nonneg {v : Place R} (e : Eval v) (X t) : 0 ≤ e.slope X t
  slope_anti {v : Place R} (e : Eval v) (X) : Antitone (e.slope X)
  slope_right {v : Place R} (e : Eval v) (X t) : ContinuousWithinAt (e.slope X) (Ioi t) t
  integral_slope {v : Place R} (e : Eval v) (X t) :
    ∫ s in Ioc 0 t, e.slope X s = e.trace X t
  lowerSemicontinuous_slope (v : Place R) (X t) :
    LowerSemicontinuous (fun e : Eval v => e.slope X t)
  slope_bundle {v : Place R} (e : Eval v) (A : R.Bundle) (t) :
    e.slope A.obj t = A.rank
  slope_le_of_epic {v : Place R} (e : Eval v) {X Y} {f : Mor X Y} (hf : f.Epic) (t) :
    e.slope Y t ≤ e.slope X t
  done_iff {v : Place R} (e : Eval v) (X t) : e.Done X t ↔ e.slope X t = 0

class SlopeTensor (R : Arith) : Prop extends SlopeKit R where
  slope_tensor {v : Place R} (e : Eval v) (X Y t) :
    e.slope (X ⊗ₒ Y) t = e.slope X t * e.slope Y t
  slope_mul_trace_le {v : Place R} (e : Eval v) (X Y t) :
    e.slope X t * e.trace Y t ≤ e.trace (X ⊗ₒ Y) t
  trace_le_slope_mul {v : Place R} (e : Eval v) (X Y t) :
    e.trace (X ⊗ₒ Y) t ≤ e.slope X 0 * e.trace Y t
  len_le_slope_mul {v : Place R} (e : Eval v) (X) {Y} (hy : v.IsLocal Y) :
    e.len (X ⊗ₒ Y) ≤ e.slope X 0 * e.len Y
  loss_le_slope_mul {v : Place R} (e : Eval v) (X Y) :
    e.loss (X ⊗ₒ Y) ≤ ENNReal.ofReal (e.slope X 0) * e.loss Y

namespace Place.Eval

export TraceKit (trace_mono trace_of_nonpos len_reduce trace_reduce trace_bundle
  trace_tensor_bundle trace_le_of_epic trace_le_of_monic trace_iso trace_eq_len trace_ker
  trace_short trace_short_add loss_short loss_eq_len loss_tensor_bundle)

export SlopeKit (hasDeriv_trace tendsto_trace_div continuous_trace_time slope_nonneg slope_anti
  slope_right integral_slope lowerSemicontinuous_slope slope_bundle slope_le_of_epic done_iff)

export SlopeTensor (slope_tensor slope_mul_trace_le trace_le_slope_mul len_le_slope_mul
  loss_le_slope_mul)

end Place.Eval
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
