module

public import OAI.ArithmeticGeometry.Langlands.Script.PalColumn
public import OAI.NumberTheory.Langlands.AF.ColumnsProd

/-!
# Request solution as a column formula
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script

open scoped NumberTheory.Langlands.Ac

open NumberTheory.Langlands.ED
open scoped Scalar

variable {L : Type} {ar : L → Type} [∀ l, Finite (ar l)]

namespace Req

open NumberTheory.Langlands

variable {J : Type} [Fintype J]

section
variable {C D : Ac.{0}} [Scalar C] [Scalar D]
variable (F : AF C D) {X : C} {X' : D} (a : IsoA (F X) X')

theorem carries_row (hs : Scalar.Pres F) (c : J → K0) :
    F.Carries (F.biproFrame (fun _ => a)) a (row X c) (row X' c) :=
  AF.carries_finset_sum _ (fun j => hs.carries _ (F.carries_proj_bipro (fun _ => a) j))

omit [Scalar C] [Scalar D] in
theorem carries_sel {I : Type} [Finite I] (s : I → J) :
    F.Carries (F.biproFrame (fun _ => a)) (F.biproFrame (fun _ => a)) (sel X s) (sel X' s) :=
  F.carries_bipro_lift _ _ (fun i => F.carries_proj_bipro (fun _ => a) (s i))

variable [Abel C] [Abel D]

theorem colVia_sol (he : F.Exact) (hs : Scalar.Pres F) (R : Req ar J)
    (g : Pal ar X) (p : J → Sb X) :
    F.colVia a (R.sol g p) = R.sol (fun l => F.colVia a (g l)) (fun j => F.subVia a (p j)) := by
  rw [AF.colVia, sol, sol, he.subVia_inf, he.subVia_inf,
    F.subVia_prodPi, he.subVia_finset_inf, he.subVia_finset_inf]
  refine congrArg₂ (· ⊓ ·) (congrArg (_ ⊓ ·) (congrArg _ (funext fun c => ?_)))
    (congrArg _ (funext fun k => ?_))
  · exact (carries_row F a hs c).subVia_ker he
  · exact (carries_sel F a k.2).subVia_pull he _

end

def solutionColumn (R : Req ar J) : PalColumn ar J J where
  cut := R.sol
  natural F he hs _ _ a := R.colVia_sol F a he hs

end Req
end OAI.ArithmeticGeometry.Langlands.Script
