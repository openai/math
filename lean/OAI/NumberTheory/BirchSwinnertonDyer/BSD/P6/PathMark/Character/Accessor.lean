module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Pigment
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.Ch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.Ch

/-! Access to the definition of the character. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character

open BSD.Plate

theorem ch_eq {S : QP ℚ} {d : ℤ} (x : VB.K S d) :
    VB.ch x = pigment x := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character
