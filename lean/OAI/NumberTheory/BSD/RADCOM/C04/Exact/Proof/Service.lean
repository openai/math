module

public import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Theory
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Theory
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Affine
public import OAI.NumberTheory.BSD.RADCOM.C07.E.KD
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Ops.Tensor
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Ops.Plus
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Ops.Strong
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Proof.Regular

/-!
# Exactness services
-/

namespace OAI.NumberTheory.BSD.RADCOM
open Coh Sheet.Table

public theorem rfTransport : RFTransport where
  map F := IsRF.map F
  reflect F := IsRF.of_map F

public theorem rTheory [SlotTheory] [SlotAffine] : RTheory where
  regular _ _ P _ := regular_of_ops (IsRF.zero P) (fun {_ _} => IsRF.plus) (fun {_ _} => IsRF.right)

public theorem restrictionTheory [RFTransport] [RTheory] [KDTheory] :
    RestrictionTheory where
  regular_here W _ _ _ P :=
    have := KDTheory.kd W P
    RTheory.regular W P

end OAI.NumberTheory.BSD.RADCOM
