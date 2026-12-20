module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Extra
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} [C.Tensor] [C.Rectangle] {n : ℕ}

/-- Cut used in spectator tests, on `T * P * X`:
`D` on `T * P` supplies diagonal constraints,
`M` is a cut on `P * X`, each mask `K j` on `T` gives a further
constraint with a target `Z j` on `P * X`.
-/
def spectCut (T P : C.Ob) (D : C.Cut) (K : Fin n → C.Cut)
    (X : C.Ob) (M : C.Cut) (Z : Fin n → C.Cut) : C.Cut :=
  Finset.univ.fold (· ⊓ ·) (D * X.full ⊓ T.full * M)
    fun j => T.cross (P*X) (K j) (Z j)

/-- Compare ranks with two choices of masks. -/
structure SpectBound [C.Length] (T P : C.Ob) (D : C.Cut) (K K' : Fin n → C.Cut)
    (r : ℝ) : Prop where
  d_le : D ≤ (T * P).full
  k_le (j) : K j ≤ T.full
  k'_le (j) : K' j ≤ T.full
  bound (X : C.Ob) (M : C.Cut) (Z : Fin n → C.Cut)
      (hM : M ≤ (P * X).full) (hZ : ∀ j, Z j ≤ (P * X).full) :
    |len (spectCut T P D K X M Z) - len (spectCut T P D K' X M Z)| ≤ r * X.rk

end OAI.NumberTheory.BSD.RADCOM.Sheet
