module

public import OAI.NumberTheory.Langlands.TensorSb
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.BiproDefs

/-! Tuple objects; leakage. -/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Script.Generic

open NumberTheory.Langlands

open scoped Ac

variable {C : Ac.{0}} [Abel C] [Measured C]

/-- Tuple object. -/
abbrev Vec {C : Ac} (I : Type) [Finite I] (Y : C) := bipro (fun _ : I => Y)

/-- Projection of tuple object. -/
abbrev proj {C : Ac} {I : Type} [Finite I] (Y : C) (i : I) : Mor (Vec I Y) Y :=
  bipro.proj _ i

/-- Rank cost of a failure to carry A into B. -/
def leak {X Y : C} (f : Mor X Y) (A : Sb X) (B : Sb Y) : ℝ :=
  (len C).rk (A.incl ≫ₐ f ≫ₐ B.proj)

/-- Tupling under a spectator. -/
def wrap {C : Ac} [Tensor C] {I : Type} [Fintype I] {X Z Y : C}
    (f : I → Mor X (Z ⊗ₒ Y)) : Mor X (Z ⊗ₒ Vec I Y) :=
  ∑ i, f i ≫ₐ Z ◁ₐ bipro.incl (fun _ => Y) i

end OAI.ArithmeticGeometry.Langlands.Script.Generic
