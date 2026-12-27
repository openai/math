module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Garden
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Fibered
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Latch.Parameter
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ehresmann

/-!
# Bundle property of a Flower
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo

open Plate Ad.Door

namespace Flower

variable {L : Latch} {d : ℕ} (F : Flower L d)

theorem woven : F.Y.Woven := by
  exact F.proj.woven

theorem threaded : F.Y.Threaded L.param := F.woven.threaded _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Flower
