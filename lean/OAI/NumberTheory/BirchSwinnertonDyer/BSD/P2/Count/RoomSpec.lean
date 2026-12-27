module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Room
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Proof.Room

/-!
# Global counting calculation
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

namespace Count

theorem room_realization {σ : Scale} (c : Coords σ) {F : Level} {p : Pole}
    (hp : p.Valid F) (I : Index) : RoomRealization c F p I := by
  exact Proof.room_realization c hp I

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count
