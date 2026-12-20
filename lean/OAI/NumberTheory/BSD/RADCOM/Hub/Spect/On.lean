module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Spect.Defs

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Tensor] [C.Rectangle] {n : ℕ}

def spectSlice (T P : C.Ob) (D : C.Cut) (K : Fin n → C.Cut)
    (a b M : C.Cut) (Z : Fin n → C.Cut) : C.Cut :=
  Finset.univ.fold (· ⊓ ·) ((D*b ⊔ (T*P).full*a) ⊓ T.full*M)
    fun j => K j * (P.full*b) ⊔ T.full * Z j

def SpectOn [C.Length] (T P : C.Ob) (D : C.Cut) (K K' : Fin n → C.Cut) (r : ℝ) (Y : C.Ob) : Prop :=
  ∀ a b, a ≤ b → b ≤ Y.full →
    ∀ M Z, P.full*a ≤ M → M ≤ P.full*b → (∀ j, P.full*a ≤ Z j) → (∀ j, Z j ≤ P.full*b) →
    |len (spectSlice T P D K a b M Z) - len (spectSlice T P D K' a b M Z)| ≤ r*(len b - len a)

end OAI.NumberTheory.BSD.RADCOM.Sheet
