module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Ordinary
public import OAI.NumberTheory.Langlands.Digit.Scale.OrdinaryGeom

/-!
# Ordinary replica labels have finite rate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

instance (o : OrdFrame) (D : o.replica) :
    o.digitScale.Rate (fun i => D.seq i) := ⟨o.finiteRate D⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
