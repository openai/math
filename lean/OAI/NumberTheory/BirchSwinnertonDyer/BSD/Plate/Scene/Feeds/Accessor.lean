module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Wet
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Pour
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Pour

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds
open Sing

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
variable {A : Scene X} {B : Scene E} {t : ℕ} {e : E} {f : X → E}

theorem pour_eq_wet (h : A.Feeds B t e f) (M : Type) [AddCommGroup M] :
    h.pour M = h.wet M := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds
