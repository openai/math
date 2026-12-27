module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Pitch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.PitchImpl
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Pitch

/-!
# Marker equation for tether
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
open _root_.CategoryTheory CategoryTheory Limits
open P3.Stars

open Log
namespace Backdrop

variable {C : Context} (D : Backdrop C) (Y : Primary)
variable {p : Packet} (hp : Here C p.face)

@[reassoc]
theorem marker_tether {P : Pool C} (e : Free P (D.foot p.face)) :
    D.marker Y hp ≫ (D.tether Y hp e).hom = D.shot Y p P := by
  exact (D.tetherImpl Y hp e).2.1

end Backdrop
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
