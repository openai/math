module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Spec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Square
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip.Pulse

/-!
# Tuning theorems for square and pulse assembly
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip
open P4

theorem Square.tune (T : Primary) (w : ℝ) (hw : 0 < w) : Square.Tuned T w := by
  exact Square.tuned T hw

theorem Pulse.tune (T : Primary) (w C D : ℝ) (hw : 0 < w) (hc : 0 ≤ C) (hd : 1 ≤ D) :
    Pulse.Tuned T w C D := by
  exact Pulse.tuned T hw hc hd

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Odd.Trip
