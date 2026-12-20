module
public import OAI.NumberTheory.BSD.RADCOM.C11.Pad.Defs

/-! # Distinguished cuts: regular cuts at probe zero -/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Words

def distinguish {C : Sheet} [C.Tensor] {X : C.Ob} {P : Type} [Zero P]
    (w : Words X P) : Realize.Distinguish X :=
  fun _ _ _ _ => (w.chart 0).Reg

end OAI.NumberTheory.BSD.RADCOM.C11.Words
