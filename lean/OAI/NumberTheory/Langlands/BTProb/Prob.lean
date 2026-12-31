module

public import OAI.NumberTheory.Langlands.BTDefs

/-!
# Bundled BT space in probability units
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

/-- A BT space in probability units, with basepoint 0. -/
structure BTProb where
  carrier : Type
  [zero : Zero carrier]
  [lattice : Lattice carrier]
  [ranked : Ranked carrier]
  [bt : BT carrier]
  [metric : MetricSpace carrier]
  [btMetric : BTMetric carrier]
  [rankCC : RankCC carrier]
  mass : BT.mass carrier = 1
  rk_zero : rk (0 : carrier) = 0

namespace BTProb

instance : CoeSort BTProb Type := ⟨carrier⟩
attribute [coe] carrier
attribute [instance] zero lattice ranked bt metric btMetric rankCC

end BTProb

end OAI.NumberTheory.Langlands
