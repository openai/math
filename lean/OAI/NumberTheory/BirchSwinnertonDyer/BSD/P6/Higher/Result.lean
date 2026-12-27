module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.PeriodField
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Exhibit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Perennial.Ladder


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
noncomputable section

open BSDSpec.Periods

theorem plateField_le {b : ℕ} (hb : 2 ≤ b) : plateField b ≤ field b := by
  exact Perennial.covered hb

theorem periodField_le {b : ℕ} (hb : 2 ≤ b) : field b ≤ exhibitField b := by
  exact Perennial.vista.le hb

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
