module

public import OAI.NumberTheory.BSD.C05.Gauss.Frame
public import OAI.NumberTheory.HeckeWeil.AR.GeometryDefs
public import Mathlib.Algebra.BigOperators.Expect

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.GFrame

open scoped BigOperators Classical
open HeckeWeil.AR (pair)

variable {ι U F : Type*}

/-- Input from two sets of independent signs. -/
def signPair (s : ι ⊕ ι → Bool) : Pair ι :=
  (fun i => if s (.inl i) then -1 else 1,
   fun i => if s (.inr i) then -1 else 1)

variable [Fintype ι] [Neg U] [Dist F] [Zero F]

/-- Each sign input's width can be killed near X, yet averaged width
is bounded below in the intermediate-scale neighborhood of X. -/
structure Opening (ok : F → Prop) (p : U → F) (c : Pair ι → U)
    (X : F) (R δ C : ℝ) : Prop where
  kill (s : ι ⊕ ι → Bool) : ∃ Y, ok Y ∧ dist X Y ≤ C ∧
    0 ≤ pair (p (c (signPair s))) Y + pair (p (-c (signPair s))) Y
  width (Y) (hok : ok Y) (hY : dist X Y ≤ δ * R) :
    𝔼 s, (pair (p (c (signPair s))) Y + pair (p (-c (signPair s))) Y) ≤ -δ

end OAI.NumberTheory.BSD.GFrame
