module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ActorWorld
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Actor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Actor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.ActorImpl

/-!
# Actor view
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Mesh

public theorem Actor.hasView : Nonempty (ActorView drWave Actor pulse gal dr) := by
  exact ⟨(actorModel drWave (fun _ => rfl)).table⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
