module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tiny.TinyLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory.PitchLaw

/-!
# The canonical raw sigma-field and pitch
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


open Arith Measurements Filter _root_.MeasureTheory
open scoped Ac PF.PrimeCentral _root_.Topology

variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

namespace Conservatory

variable (c : Conservatory B) (p : Nat.Primes)

/-- Based on Borel events, before completion. -/
abbrev drizzle : MeasurableSpace (c.Sky p) := Tiny.mist haze (fun _ => inferInstance)

theorem pitch_measurable {f : (B.prime p).Eval → ℝ} (hf : Continuous f) :
    Measurable[c.drizzle p] (fun i => f (c.harp i).pitch) :=
  Tiny.mist_obs _ _ (c.obs_pitch.comp hf) (.of_forall fun s =>
    (hf.comp ((c.X s).world p).continuous_eval).measurable)

end Conservatory
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
