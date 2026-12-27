module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Score
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Good
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.VoiceBalcony
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Good.GoodWalk

/-!
# Creating slots
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter MeasureTheory
open scoped Topology

namespace BSD.P2.Tape
open H
variable {A : Arith}

variable [Shifts A] [H.Good A] (T : Tape A) [T.Good]

theorem Choir.exists_arrangement :
    ∃ S : Arrangement T, ∀ p, T.Echo p → Laws S p := by
  exact @Choir.assemble A (H.Good.walk A) T _

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
