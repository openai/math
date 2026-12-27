module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Base
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Cell
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Model.Shade.Leaf

/-!
# Concrete cell module for slots
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot

open P2 P2.Count P2.Primary Model

@[instance_reducible] def prism (σ : Scale) {F : Level} (v : FPlace F) : Prism F where
  R := Twist (Ink v.p) F
  coeff := Twist.inc (Ink v.p)
  cells := belt v.p
  ideal D B s n r := cellIdeal v.p σ (s.beta v) D B n r

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot
