module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Exact
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.VenueTask
public import OAI.NumberTheory.BSD.RADCOM.Cat.Saturation.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.FullScale

/-!
# Saturation upgrades
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet

class UpgradeTask [UPTheory] : Prop where
  upgrade (C : Sheet) [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]
    [C.Ab] [C.Complete] [C.FullScale] [C.Sat] (char : ℚ →+* (1 : C.Ob).End) :
    Tail C ∧ EpiLift C ∧ ExactComm C

end OAI.NumberTheory.BSD.RADCOM.Split
