module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GearChord
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz.Era.Finale

/-!
# The P6 arithmetic maneuver

Theorem: the Gear chord for every Epoch.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz

public theorem chord (e : Epoch) : Gear.Chord e := by
  exact Era.chordImpl e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Jazz
