module
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Defs
public import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Gram

/-!
# Calibration of an interval of prefixes

Generic data used to transfer calibration from phase systems (where it
comes from single matched pairs with offset zero) to renewed systems and
many simultaneous pairs.

Conventions: prefixes are primal kernels. An increase in profile gives
a decrease in prefix (`l` to `r`, where `r ≤ l`). The cone is likewise
represented by its kernel `X`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C13.Calibration

open Sheet Conservation OAI.NumberTheory.HeckeWeil.AR
open scoped Quaternion

variable {T : Tower} {C : Sheet}

/-- A pixel: pair of nested prefix cuts and a constraint; flatness conditions. -/
structure Pixel (F : Pen T C) (X l r : HMat ℕ → C.Cut) : Prop where
  flat : F.FlatCut X
  left : F.FlatCut l
  right : F.FlatCut r
  left_meet : F.FlatCut (l ⊓ X)
  right_meet : F.FlatCut (r ⊓ X)
  le {b} : b ∈ F.dom → r b ≤ l b

/-- Rank of the pixel (prefix grade, in the quotient by X). -/
def rk [C.Length] (X l r : HMat ℕ → C.Cut) (b : HMat ℕ) : ℝ :=
  len (l b) - len (r b) - (len (l b ⊓ X b) - len (r b ⊓ X b))

section
variable [C.Reg] [C.Tensor] [C.Length] (F : Pen T C) (Y : Tests T C)

/-- Gram of the grade, before quotienting by X. -/
def layer (l r : HMat ℕ → C.Cut) (b : HMat ℕ) : HMat ℕ :=
  cutGram F Y l b - cutGram F Y r b

def gram (X l r : HMat ℕ → C.Cut) (b : HMat ℕ) : HMat ℕ :=
  layer F Y l r b - layer F Y (l ⊓ X) (r ⊓ X) b

/-- A pixel calibrated on marker diagonals. -/
structure Calibrated {d : ℕ} (M : Marks d) (ta tw : ℚ)
    (X l r : HMat ℕ → C.Cut) (ε : ℝ) (q : ℍ) : Prop extends Pixel F X l r where
  cell {a w : Fin d → ℚ} : (∀ i, ta < a i) → (∀ i, tw < w i) →
    ∀ i,
      let b := M.diag a w
      CellCal (M.Y i) (M.Z i) ε q (a i) (w i)
        (rk X l r b) (gram F Y X l r b) (layer F Y l r b)
end

end OAI.NumberTheory.BSD.RADCOM.C13.Calibration
