module

public import Mathlib.Basic.Complex.Basic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Refinement
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Intertwines

/-!
# Generating intertwiners

`TensorKit` is a specification of what the geometry needs to supply to
guarantee that all intertwiners are realizable.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open LatticeModifications Step
open scoped Matrix ComplexConjugate

/-- A family of Hom spaces between words. -/
abbrev Family (n : ℕ) (E : Type) := ∀ A B : Word n E, Submodule ℂ (Mat A B ℂ)

variable {n : ℕ} {E : Type}

/-- A tensor-stable, real-defined and transpose-stable family containing
the basic intertwiners: rank-one exchange, duality for rank-one steps,
and refinement into rank-one steps. -/
structure TensorKit [NeZero n] (F : Family n E) : Prop where
  one {A} : 1 ∈ F A A
  mul {A B C} {f g} : f ∈ F B C → g ∈ F A B → f * g ∈ F A C
  tensor {A A' B B'} {f g} :
    f ∈ F A B → g ∈ F A' B' → tensor f g ∈ F (A ++ A') (B ++ B')
  transpose {A B} {f} : f ∈ F A B → fᵀ ∈ F B A
  conjugate {A B} {f} : f ∈ F A B → f.map conj ∈ F A B
  swap (σ τ : E) (d e : Bool) : swap [thin n σ d] [thin n τ e] ∈ F _ _
  cup (σ : E) : cup [thin n σ true] ∈ F _ _
  refineStep (s : Step n E) : refineStep s ∈ F _ _

/-- Family of all intertwiners. -/
def allMaps : Family n E := fun _ _ => {
  carrier := {f | Intertwines f}
  zero_mem' := intertwines_zero
  add_mem' := Intertwines.add
  smul_mem' c _ h := Intertwines.smul h c
}

/-- Generation statement (tensor invariant theory). -/
def Generation : Prop :=
  ∀ (n : ℕ) [NeZero n] (E : Type) [Finite E] (F : Family n E),
    TensorKit F → allMaps ≤ F

variable [NeZero n]

lemma allKit : TensorKit (allMaps : Family n E) where
  one := intertwines_one
  mul := Intertwines.mul
  tensor := Intertwines.tensor
  transpose := Intertwines.transpose
  conjugate h := Intertwines.map_equiv h (starRingAut : ℂ ≃+* ℂ)
  swap _ _ _ _ := intertwines_swap
  cup _ := intertwines_cup
  refineStep _ := intertwines_refineStep _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
