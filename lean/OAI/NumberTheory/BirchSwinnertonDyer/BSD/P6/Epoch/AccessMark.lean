module

import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.EpochMark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.MakeMark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch.EpochMark

/-! # Point arrow calculus accessor -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch

theorem atlas_eq (e : Epoch) {s : Finset ℝ} (hs : e.Zone s) :
    atlas e hs = (Make.pilot e hs).atlas := by
  exact (Make.atlasSeal e hs).property

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Epoch
