module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Belt
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.LayerRamp.Ramp

/-!
# Static ramps in a chamber

At the center and at terminals the paths are prescribed as specialization
of a generic flag.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Belt

open Arith Mixed

variable {p : Nat.Primes} {R : Arith} {s : Spindle R} (L : Belt p s)

/-- The ramp of the tapered flag for a jump (or center). -/
def profile (k : ℤ) : LayerRamp L.X := ⟨L.b.mass, L.level k⟩

/-- Static ramp point for a jump (or center) at height `t`, evaluated. -/
def static [LMS.RevalueAPI.{0}] {v : R.Place} (e : v.Eval) (hx : 0 < L.X.rank)
    (k : ℤ) (t : ℝ) : e.system (L.X.row hx) :=
  (L.profile k).pt e hx t

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Belt
