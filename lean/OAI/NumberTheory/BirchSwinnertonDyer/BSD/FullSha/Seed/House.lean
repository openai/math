module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesGrowth

/-!
# House
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open P2

namespace Seed

/-- Integral with archimedean log-house ≤ c. -/
def House (c : ℝ) (x : Qbar) : Prop := (c • Pole.H).Fits x

end Seed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
