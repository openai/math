module

public import Mathlib.Data.ZMod.Basic

/-! Bit strings; a lightweight import for the bit-cost API. -/

@[expose] public section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

abbrev Bits (ι : Type) := ι → ZMod 2

variable {ι κ : Type}

/-- Reindex bitstrings (push forward positions). -/
def Bits.reindex (e : ι ≃ κ) : Bits ι ≃ Bits κ :=
  Equiv.arrowCongr e (Equiv.refl _)

lemma Bits.reindex_apply (e : ι ≃ κ) (x : Bits ι) :
    reindex e x = x ∘ e.symm := rfl

lemma Bits.symm_reindex_apply (e : ι ≃ κ) (y : Bits κ) :
    (reindex e).symm y = y ∘ e := rfl

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
