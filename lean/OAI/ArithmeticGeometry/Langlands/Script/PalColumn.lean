module

public import OAI.ArithmeticGeometry.Langlands.Script.Request
public import OAI.ArithmeticGeometry.Langlands.Script.Scalar.ScalarPres
public import OAI.NumberTheory.Langlands.AF.Columns

/-!
# Column formulas
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script

open NumberTheory.Langlands

open scoped Ac

open ED
open scoped Scalar

variable {L : Type} {ar : L → Type} [∀ l, Finite (ar l)]

/-- A natural column (think: PP formula) over relation symbols and some unary supports. -/
structure PalColumn (ar : L → Type) [∀ l, Finite (ar l)] (S J : Type) [Finite J] where
  cut {C : Ac.{0}} [Abel C] [Scalar C] {X : C} :
    Pal ar X → (S → Sb X) → Sb (copies J X)
  natural {C D : Ac.{0}} [Abel C] [Abel D] [Scalar C] [Scalar D]
    (F : AF C D) (he : F.Exact) (hs : Scalar.Pres F)
    {X : C} {X' : D} (a : IsoA (F X) X') (g : Pal ar X) (p : S → Sb X) :
    F.colVia a (cut g p) =
      cut (fun l => F.colVia a (g l)) (fun s => F.subVia a (p s))

namespace PalColumn

variable {S J : Type} [Finite J]

def zero : PalColumn ar S J where
  cut _ _ := ⊥
  natural _ _ _ _ _ _ _ _ := AF.subVia_bot ..

end PalColumn
end OAI.ArithmeticGeometry.Langlands.Script
