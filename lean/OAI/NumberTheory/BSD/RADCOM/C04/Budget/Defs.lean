module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic

/-!
# Syntax for passing grid budgets

These are formal costs on lattice terms in an array of generators. In
application these dominate the actual costs, allowing a partition-defect
estimate here to pass to the final grid.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Budget

/-- Row index type `I`, column (site) type `J`. -/
inductive Term (I : Type*) (J : Type*)
  | bot | top
  | atom : I → J → Term I J
  | sup : Term I J → Term I J → Term I J
  | inf : Term I J → Term I J → Term I J

variable {I : Type*} {J : Type*}

section Eval
variable {L : Type*} [Lattice L]

def Term.eval (lo hi : L) (x : I → J → L) : Term I J → L
  | .bot => lo
  | .top => hi
  | .atom i j => x i j
  | .sup a b => Term.eval lo hi x a ⊔ Term.eval lo hi x b
  | .inf a b => Term.eval lo hi x a ⊓ Term.eval lo hi x b

/-- Kernel evaluation (bot becomes `hi`, top becomes `lo`). -/
def Term.evalK (lo hi : L) (x : I → J → L) : Term I J → L :=
  Term.eval (L := Lᵒᵈ) hi lo x
end Eval

variable [Fintype J]

/-- Successively adjoin the generators in one row. -/
def Term.cover (i : I) (t : Term I J) : Term I J :=
  (Finset.univ : Finset J).toList.foldl (fun u j => u.sup (.atom i j)) t

structure Law (b : Term I J → ℝ) : Prop where
  bot : b .bot = 0
  submod (t u : Term I J) : b (t.sup u) + b (t.inf u) ≤ b t + b u
  cover (i : I) (t : Term I J) : b (t.cover i) = b .top

def defect (b : Term I J → ℝ) (i : I) : ℝ :=
  (∑ j, b (.atom i j)) - b .top

end OAI.NumberTheory.BSD.RADCOM.C04.Budget
