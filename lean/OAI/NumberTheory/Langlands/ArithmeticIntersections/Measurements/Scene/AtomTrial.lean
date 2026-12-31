module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene
import all OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene

/-!
Trials are atoms. Separated for build stability.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open scoped Ac

theorem Scene.ofTrial_atom {C : Ac.{0}} [Tensor C] {good : C → Prop} {H : Type}
    [Zero H] (p : Scene C H good) {L : Type} [Finite L] (x : Trial H good L) :
    ∃ a, Probe.atom a = p.ofTrial x :=
  ⟨_,rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
