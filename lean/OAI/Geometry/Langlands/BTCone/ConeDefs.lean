module

public import OAI.NumberTheory.Langlands.CAT0Defs

/-!
# Dilational BT spaces

Familiar examples are the cones of flags with their lattice operations.
-/

@[expose] public section
namespace OAI.Geometry.Langlands

open NumberTheory.Langlands

/-- Compatibility predicate for dilational BT cones. Impose together with
`[Ranked X] [BT X] [BTMetric X]`. -/
class BTCone (X : Type*) [Lattice X] [PseudoMetricSpace X] [Zero X] : Prop extends CAT0Cone X where
  dilate_mono (r : ℝ) : Monotone (dilate r : X → X)

end OAI.Geometry.Langlands
