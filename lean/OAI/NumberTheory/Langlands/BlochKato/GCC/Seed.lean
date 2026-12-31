module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.ContinuousMap.LocallyConstant

/-!
# Minimal syntax for Same
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC


/-- Tate splitting condition on all open subgroups of Γ. -/
def Tate (Γ : Type) [Group Γ] [TopologicalSpace Γ] : Prop :=
  ∀ U : Subgroup Γ, IsOpen (U : Set Γ) →
  ∀ c : U → U → Circle, IsLocallyConstant (Function.uncurry c) →
  (∀ x y z : U, c x y * c (x*y) z = c y z * c x (y*z)) →
  ∃ b : U → Circle, Continuous b ∧ ∀ x y, b x * b y = c x y * b (x*y)

variable {I : Type}

/-- Basis vector in the weight lattice. -/
def basisWt (i : I) : I → ℤ := by classical exact Pi.single i 1

/-- Phase of a weight. -/
def phase [Fintype I] (t : I → Circle) (v : I → ℤ) : Circle :=
  ∏ i, t i ^ v i

end OAI.NumberTheory.Langlands.BlochKato.GCC
