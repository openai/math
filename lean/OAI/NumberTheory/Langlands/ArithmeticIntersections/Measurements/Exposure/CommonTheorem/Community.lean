module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Common
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Request

/-!
# Scene-independent realization
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure

open Vertical Oscillator OC

class CommonTheorem [VerticalSystem] : Prop where
  request {p : ℕ} [Fact p.Prime] {N L I J : Type} [Nontrivial N] [Finite L] [Finite J]
      (R : Request p N L I J) (_ : R.Managed) {s : Scale} (f : Frame s) :
    Common (fun c : FixedScene f p N => R.exactObs c.toLocalScene)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure
