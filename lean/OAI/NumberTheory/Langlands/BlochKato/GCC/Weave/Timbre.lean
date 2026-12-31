module

public import OAI.LieTheory.Langlands.SubTor.RootDefs
public import Mathlib.Algebra.Lie.OfAssociative

/-!
# A Lie algebra module with prescribed weight
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open LieTheory.Langlands

open Function
open scoped RealInnerProductSpace
open Complex (I)


variable {G : Type} [Group G] [TopologicalSpace G]
  {T : SubTor G} {C : T.Chamber}

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

abbrev Gesture (G V : Type) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] :=
  LieAlg G →ₗ⁅ℝ⁆ (V →L[ℂ] V)

def Schur (d : Gesture G V) : Prop :=
  ∀ f : Module.End ℂ V, (∀ x v, f (d x v) = d x (f v)) → ∃ c : ℂ, f = c • 1

open Classical in
def Timbre (C : T.Chamber) (a : T.h) : Prop :=
  ∃ m : T.h, (∀ b ∈ C.simple, ⟪m,T.coroot b⟫ = if b = a then 1 else 0) ∧
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℂ V)
      (_ : FiniteDimensional ℂ V) (d : Gesture G V) (v : V),
      Schur d ∧ v ≠ 0 ∧ ∀ x : T.h, d x.val v = (⟪m,x⟫ * I : ℂ) • v

end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
