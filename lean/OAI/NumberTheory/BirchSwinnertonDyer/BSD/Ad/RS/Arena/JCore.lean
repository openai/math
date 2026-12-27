module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.ArenaCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.EnergyCore

/-! # Regular arena energy

A canonical notation for finite-period transport energy. For regular
fields this agrees with `a.energy` for any primitive; don't use for
other fields.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set _root_.Filter Filter Topology Metric
open MeasureTheory CAT
open scoped NNReal ENNReal Real

namespace Arena

variable {R Γ : Type} [TopologicalSpace R] [Surface R] [Group Γ] [MulAction Γ R]
  [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R]
  {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]

def J (a : Arena R Γ) (f : R → X) : ℝ :=
  Classical.epsilon fun v ↦ ∀ e : Primitive X, v = a.energy e.toCharge f

end Arena
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
