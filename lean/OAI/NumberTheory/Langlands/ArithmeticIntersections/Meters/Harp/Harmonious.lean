module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp.HarpFits
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Calibration

/-!
# Price calibration along the harp
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {p : Nat.Primes} {N : Type}
open Patchwork

namespace Harp

open Analysis.Langlands Probability.Langlands

variable [Full B.R] (h : Harp B p N)

/-- Prices calibrated at the stage scale. -/
structure Harmonious : Prop where
  heat (s) : (h.X s).Q.Calibration (scale s)

variable {h}

lemma Harmonious.through (cal : h.Harmonious) (s) {X Y : (B.prime p).L}
    (hx : Bundle.BoundedSlopes X) (hy : Bundle.BoundedSlopes Y)
    (f : Mor X Y) {J : ℝ} (hJ : 0 ≤ J) :
    (h.scene s).through (scale s * J) f =
      wExtend (↑(scale s) * thermal ((B.prime p).singLaw (h.sample s) f) J) := by
  have b := ((cal.heat s).loc (PF.post B p) (h.i s) hx hy 0 0 f).cost
    (mul_nonneg (scale_pos s).le hJ)
  rw [sub_zero, mul_div_cancel_left₀ _ (scale_pos s).ne'] at b
  exact congrArg wExtend b

end Harp
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
