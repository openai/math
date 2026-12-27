module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPTensor

/-!
# Ordered Kronecker products

Convenient for joint-success formulas.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack
open Log

variable {I : Type*}

/-- Products of dimensions. -/
@[instance_reducible]
def shapes (m : I → Shape) : List I → Shape
  | [] => 1
  | i::l => m i * shapes m l

@[simp] lemma shapes_nil (m : I → Shape) : shapes m [] = 1 := rfl
@[simp] lemma shapes_cons (m : I → Shape) (i l) :
    shapes m (i::l) = m i * shapes m l := rfl

variable {m n : I → Shape} {R : Type*} [Ring R]

/-- Ordered external product. -/
def kronList (a : ∀ i, Matrix (m i) (n i) R) :
    ∀ l, Matrix (shapes m l) (shapes n l) R
  | [] => (1 : Matrix (1 : Shape) (1 : Shape) R)
  | i::l => mkron (a i) (kronList a l)

lemma kronList_nil (a : ∀ i, Matrix (m i) (n i) R) :
    kronList a [] = (1 : Matrix (1 : Shape) (1 : Shape) R) := rfl

lemma kronList_cons (a : ∀ i, Matrix (m i) (n i) R) (i l) :
    kronList a (i::l) = mkron (a i) (kronList a l) := rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pack
