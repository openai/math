module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Degree.Defs
public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Clamp
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.Defs

/-! Comparison of d with the scalar degrees. -/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C11

/-- Reconstruction. -/
class DeltaQuad : Prop where
  quad
    {C : Sheet} [C.Linear KB] [C.Length] [C.Complete] [C.Ab]
    {V : C.Ob} {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ]
    {g : Grid V I Λ} {A : Atlas I Λ} {Y} (hY : (g.d A).Reg Y)
    (x : I → ℤ) :
    ((g.d A).deg Y).quad (fun i ↦ x i) = (g.delta A x).deg Y

/-- Passing from the scalar domain to the d domain does not change
charged calls for charges on d-regular cuts. -/
class DeltaCalls : Prop where
  calls
    {C : Sheet} [C.Linear KB] [C.Length] [C.Complete] [C.Ab]
    {V : C.Ob} {I Λ : Type} [Fintype I] [DecidableEq I] [Fintype Λ]
    (g : Grid V I Λ) (A : Atlas I Λ) (x : I → ℤ)
    {J : Type} [Fintype J] (F : J → C.Cut) (a : J → ℝ)
    (hF : ∀ j, (g.d A).Reg (F j)) (ha : ∀ j, 0 ≤ a j) :
    (((g.d A).test ((1 : Beta).sq (fun i ↦ x i))).addCuts F a).H =
      ((g.delta A x).addCuts F a).H

end OAI.NumberTheory.BSD.RADCOM.C11
