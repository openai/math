module

public import OAI.NumberTheory.Langlands.Tensor.Sheet.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Pi

/-!
# Label sheets

A label tap inserts primitive indicators in a function algebra. We can
pass its results to other algebras using `Sheet.map` on an algebra hom.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open Tensor

variable {E K L ι : Type} [Finite ι]

open Classical in
def label [Zero K] [One K] (x : E) (f : L → ι) : Sheet E (L → K) :=
  Sheet.mk (.single x (fun _ => 0)) fun i l => if f l = i then 1 else 0

def labels [CommSemiring K] (pts : Finset E) (f : L → ι) : Sheet E (L → K) :=
  ∏ x ∈ pts, label x f

end OAI.NumberTheory.Langlands.Bose
