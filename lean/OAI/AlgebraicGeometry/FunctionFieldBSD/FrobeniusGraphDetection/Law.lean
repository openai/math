module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Spec
import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.Gap
import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusGraphDetection.VacBase

/-!
# Detection

The detection theorem: a uniform rank test with quantitative normalized
gap, for any comparison satisfying `Vacuum`, `Charged`, `Better`.
-/

public section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Detection

theorem uniform_gap {k C : Type} [Field k] [CommRing C] [Algebra k C]
    [FiniteDimensional k C] {q : ℕ} (s : Stage k C q) : UniformGap s := by
  apply s.gap
  intro ι _ S v h
  obtain ⟨d⟩ : Nonempty (VacBasis v) := inferInstance
  exact d.bound_of_invisible (fun _ hw => hw.zero)

instance law : DetectionLaw where
  gap := uniform_gap

end OAI.AlgebraicGeometry.FunctionFieldBSD.Detection
