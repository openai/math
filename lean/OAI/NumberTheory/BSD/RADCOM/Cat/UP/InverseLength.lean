module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Inverse
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map

/-!
# Inverse preserves length
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map


variable {C D : Sheet} [C.Length] [D.Length] (F : C.Map D)

instance [F.Total] [F.ObBijective] [F.PP] [F.Embeds] [F.LengthPreserving] :
    F.inverse.LengthPreserving where
  len_cut d u := by
    rw [← F.len_cut (F.dom_all _) (F.inverse.cut_le_full d u), cut_inverse]

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map
