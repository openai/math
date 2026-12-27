module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Syzygy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.TrimSyzygy.Pass
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Trim.Center.Every


public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

theorem syzygy : BSDSpec.Sonar.Trim.Syzygy := by
  exact TrimSyzygy.pass (TrimSyzygy.strip BSDSpec.Sonar.Trim.Center.every)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar
