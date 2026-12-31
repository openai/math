module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Engine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Placement

/-!
# Heavy sensor lemma interface
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF


/-- Comparison certificates for sensors. In any regulator allowing
literal transfer one can fund the new tests. -/
class EngineAPI [VerticalSystem] : Prop where
  engine {s : OC.Scale} {f : Oscillator.Frame s}
    {N : Type} [Nontrivial N] {X : Framed f N}
    {R : Regulator X.samples} [R.Law] :
    Transfer X R → Engine R

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
