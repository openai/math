module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Defs

/-!
# Splitting along a stack

`s.echelon` retracts hosted cuts onto split cuts, by composing split
operators for single projections. Uses one fixed ordering per index
type, independent of stack and Sheet.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet}

/-- Split a cut along a single projector. -/
def Arr.pinch (p : C.Arr) (U : C.Cut) : C.Cut :=
  U ⊓ p.ker ⊔ p.map U

namespace Stack
variable {ι : Type*} [Finite ι] (s : C.Stack ι)

/-- Projector onto one summand. -/
def proj (i : ι) : C.Arr :=
  s.inc i ⊚ s.pr i

/-- Split retraction. -/
def echelon (U : C.Cut) : C.Cut :=
  let := Fintype.ofFinite ι
  Finset.univ.toList.foldl (fun V i => (s.proj i).pinch V) U

end Stack
end OAI.NumberTheory.BSD.RADCOM.Sheet
