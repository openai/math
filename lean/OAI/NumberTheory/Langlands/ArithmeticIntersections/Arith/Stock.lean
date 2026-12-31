module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SolarGrouping
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Setup
public import OAI.NumberTheory.Langlands.LMS.Paste
public import OAI.NumberTheory.Langlands.LMS.CenterAPI
public import OAI.NumberTheory.Langlands.LMS.Convolution
public import OAI.NumberTheory.Langlands.PadDefs

/-! # Local supply for the firing argument -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

/-- Common inputs independent of an arithmetic. -/
class Equipment : Prop extends LMS.CenterAPI.{0}, EvalRank

/-- Inputs at an arithmetic with enough closure properties for selection.
Not specific to a script, kit or stage. -/
class Stock (R : Arith) [HaveSun] [Full R] : Prop
    extends GroupingKit R, SolarGrouping R where
  paste (v : R.Place) : v.sections.Paste
  segment {v : R.Place} {A} {x y : v.system A} :
    v.sections.Good x → v.sections.Good y → ∀ t,
      v.sections.Good (interp x y t) ∧
      ∀ i, v.sections.rep (interp x y t) i =
        interp (v.sections.rep x i) (v.sections.rep y i) t
  generic : R.generic.Convolution
  eval {v : R.Place} (e : v.Eval) : e.system.Convolution
  evalPure {v : R.Place} (e : v.Eval) : e.system.Pure
  theory {V : Type} (f : V → R.Place) :
    (Pairwise fun i j => (f i).Coprime (f j)) → (R.setup f).Theory
  padGen (A B : Row R.B) : B.bdl.Neutral → R.generic.Pad A B
  padLoc (v : R.Place) (A B : Row R.B) : B.bdl.Neutral → v.system.Pad A B

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
