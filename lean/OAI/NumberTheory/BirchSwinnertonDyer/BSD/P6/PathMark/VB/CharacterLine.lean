module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB.Ch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chern
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Accessor

/-! Character on line bundles. -/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB

open BSD.Plate Character

theorem ch_line {S : QP ℚ} {L : VB S} (l : L.Rank 1) :
    (ch (K.obj L)).wt 1 = l.first := by
  rw [ch_eq]; exact pigment_line l

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.VB
