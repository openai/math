module

public import OAI.NumberTheory.Langlands.AdeleMeasurableSpace
public import OAI.NumberTheory.Langlands.AdeleDiscrete
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Idele classes are a Borel space
-/

public section

namespace OAI.NumberTheory.Langlands

theorem polishSpace_group (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] : PolishSpace G := by
  let := IsTopologicalGroup.rightUniformSpace G
  have : IsRightUniformGroup G := { uniformity_eq := rfl }
  have : (uniformity G).IsCountablyGenerated := by
    rw [IsRightUniformGroup.uniformity_eq]
    infer_instance
  have : CompleteSpace G := IsRightUniformGroup.completeSpace_of_weaklyLocallyCompactSpace G
  have : TopologicalSpace.IsCompletelyMetrizableSpace G :=
    .of_completeSpace_metrizable
  infer_instance

variable (K : Type) [Field K] [NumberField K]

instance : BorelSpace (IdeleClass K) := by
  have : PolishSpace (Idele K) := polishSpace_group _
  exact QuotientGroup.borelSpace (N := (Idele.principal K).range)

end OAI.NumberTheory.Langlands
