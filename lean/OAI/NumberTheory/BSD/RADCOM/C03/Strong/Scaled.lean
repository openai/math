module
public import OAI.NumberTheory.BSD.RADCOM.C03.Core
public import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Defs
import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Neutral
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor

/-!
# Transporting scales
-/

namespace OAI.NumberTheory.BSD.RADCOM.Coh

public lemma Strong.scaled {W V : Coh} [W.Strict] [V.Strict] [V.Metric]
    (F : W.Strong V) [W.Scaled] : V.Scaled where
  exists_scale t ht := by
    obtain ⟨A,B,f,a,b,r,o,i⟩ := Scaled.exists_scale (W := W) t ht
    refine ⟨_, _, F.c.arr f, F.neutral a, F.neutral b, (F.r A).trans r, ?_, F.c.iso_arrT i⟩
    rwₒ [← F.c.ob_mul, ← F.c.ob_one]
    exact F.c.arr_on o

end OAI.NumberTheory.BSD.RADCOM.Coh
