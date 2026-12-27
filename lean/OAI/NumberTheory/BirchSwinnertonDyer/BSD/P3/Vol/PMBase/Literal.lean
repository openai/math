module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Functors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Functors

/-!
# Literal series formulas for PM precision

These formulas are the terminology for when actual series on exact static
coefficients give arrows after passage to precision. They allow working with
exponential operators (negative sign convention), manipulations on exact
coefficients, and passage through changes of coefficients.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMBase

open CategoryTheory Log

variable {C : Type*} [Category* C] [Preadditive C] [CostCat C] [Linear ℝ C] [CostLinear ℝ C]
variable {W : C} {I : Type*} (A : PMBase W I)

/-- Also called fromExact. -/
abbrev warm : A.arch.exact.Cat ⥤ A.Cat :=
  A.arch.fromExact.functor ⋙ A.static.functor

variable {X Y : A.arch.exact.Cat}

/-- Series repacked in PM matrix format. -/
def repack (a : Series X Y) : PMMF W Y.n X.n :=
  fun i y x n ↦ (a n).mat i y x

/-- The series represents f literally. -/
def Tracks (a : Series X Y) (f : A.warm.obj X ⟶ A.warm.obj Y) : Prop :=
  ∃ r : Proj.Rep _ _, r.mat = A.repack a ∧ r.arrow = f

/-- The actual exponential represents f. -/
def Exponential (u : End X) (f : End (A.warm.obj X)) : Prop :=
  ∃ a : Series X X, (∀ n, n.factorial • a n = (-u)^n) ∧ A.Tracks a f

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.PMBase
