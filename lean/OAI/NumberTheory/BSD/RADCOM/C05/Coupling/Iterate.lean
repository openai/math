module
public import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Iteration
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Unfubini

/-!
# Flattening iterated extensions
-/

namespace OAI.NumberTheory.BSD.RADCOM.C05
open Sheet

public theorem iteration [UPTheory] : Iteration where
  exists_flatten := by
    intro C _ _ _ _ _ _ _ _ _ U _ V
    let z (i j : ℕ) := Encodable.encode (i,j)
    have hz : fubiniOn.Inj z := by
      rintro ⟨_,_⟩ ⟨_,_⟩ h
      cases Encodable.encode_injective h
      rfl
    have : Fact (fubiniOn.Inj z) := ⟨hz⟩
    exact ⟨{
      W := fubiniOn U V z
      free := fubiniOn.free hz
      F := UP.unfubini U V z (fun _ => C)
      injective := (UP.unfubini U V z (fun _ => C)).ob_bijective.injective
      ob X := UP.unfubini_ob (UP.Fits.const _ X)
      arr f := UP.unfubini_arr (UP.FitsArr.const _ f)
    }⟩

end OAI.NumberTheory.BSD.RADCOM.C05
