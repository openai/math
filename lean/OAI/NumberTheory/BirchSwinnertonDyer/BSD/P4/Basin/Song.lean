module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Refrain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Finale

/-! # Arithmetic residue recurrence -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin

noncomputable def song (B : Basin) (Y : Primary) : B.Song Y := by
  exact Rec.aria B Y

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin
