module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Tongs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.Orientation.Trace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Hearth.Whistle

/-!
## Test detecting the orientation sign on the vertical torus
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Hearth

open BSD.Plate

open Sing

lemma shrill (t : ℕ) :
    ∃ x : Betti (Jar t) ℂ, (Betti (Jar t) ℂ).Deg ((t+t:ℕ):ℤ) x ∧
      0 < ((cellar t).orientation.classic ℂ x).re ∧
      0 ≤ ((-1:ℂ)^(t*(t+1)/2) * bEval _ _ x (tock t)).re := by
  exact whistle_witness t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Spray.Hearth
