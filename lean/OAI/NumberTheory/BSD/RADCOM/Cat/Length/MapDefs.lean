module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Defs

/-! Length-preserving maps of sheets. -/

@[expose] public section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map
open OAI.NumberTheory.HeckeWeil.AR

variable {C D : Sheet} (F : C.Map D) [F.PP]

/-- The map preserves the given charges on cuts on objects in its domain. -/
def Preserves (q : C.Charge) (r : D.Charge) : Prop :=
  ∀ ⦃X U⦄, F.Dom X → U ≤ X.full → r (F.cut U) = q U

/-- The map preserves length on cuts on objects in its domain. -/
class LengthPreserving [C.Length] [D.Length] : Prop where
  len_cut {X U} : F.Dom X → U ≤ X.full → len (F.cut U) = len U

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
