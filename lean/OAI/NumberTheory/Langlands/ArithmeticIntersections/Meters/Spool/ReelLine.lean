module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.FloorBox

/-!
# Spooling a curve
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]
open Epoch Measurements

namespace Spool

variable {p : ℕ} [Fact p.Prime] {N : Type} {r : Epoch p N}
variable (P : Spool) (X : Lab finiteKit)

lemma blank_reel : P.reel X r.blank = r.blank := by
  simpa only [reel,blank_eq,oven_zero,Pi.zero_apply] using! r.belt_heat P.single X 0

lemma curve_reel {x y} {d} (h : r.Curve (fun _ => 1) x y d) :
    r.Curve norming (P.reel X x) (P.reel X y) (P.rate*d) := by
  simpa [single,finsum_eq_sum_of_fintype] using!
    Curve.belt P.single X (fun _ => h)

end Spool
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
