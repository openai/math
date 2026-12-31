module

public import OAI.NumberTheory.Langlands.LieAlg.LieSubgroup

/-!
# Tori in compact Lie groups — definitions

See `TorusAPI` for theory.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace
open scoped Real
open Complex (I)

namespace OAI.LieTheory.Langlands

/-- A torus in a compact Lie group:
closed, connected, abelian subgroup (hence a product of circles). -/
@[ext]
structure SubTor (G : Type*) [Group G] [TopologicalSpace G] where
  S : Subgroup G
  isClosed : IsClosed (S : Set G)
  connected : ConnectedSpace S
  comm : IsMulCommutative S

namespace SubTor

open NumberTheory.Langlands

attribute [instance] isClosed connected comm

variable {G : Type*} [Group G] [TopologicalSpace G] (T : SubTor G)

open scoped IsMulCommutative in
instance : CommGroup T.S := inferInstance

/-- Maximal among tori. -/
def IsMax : Prop :=
  ∀ T' : SubTor G, T.S ≤ T'.S → T'.S ≤ T.S

/-- Torus tangent space. The inner product here is induced from `LieAlg G`, which
is important for compatibility (the inner product on `LieAlg T.S` might differ). -/
def h : Submodule ℝ (LieAlg G) := (LieAlg.tangent T.S).toSubmodule

/-- Exponential to the subgroup. -/
def exp (x : T.h) : T.S :=
  Classical.epsilon fun t ↦ (t : G) = LieAlg.exp x.val

/-- Cocharacter lattice: `2 * π` times this is the exponential kernel. -/
def Y : Submodule ℤ T.h := Submodule.span ℤ {x | T.exp ((2 * π) • x) = 1}

/-- Character lattice. -/
def X : Submodule ℤ T.h :=
  Submodule.span ℤ {m | ∀ y ∈ T.Y, ∃ n : ℤ, ⟪m, y⟫ = n}

/-- Character associated to a weight in `X`: value on `exp x` is
`Complex.exp (⟪m, x⟫ * I)`. Values have norm one. -/
def char (m : T.h) : T.S →ₜ* ℂ :=
  Classical.epsilon fun χ ↦ ∀ x, χ (T.exp x) = Complex.exp (⟪m, x⟫ * I)

/-- A group element represents this torus automorphism, infinitesimally. -/
def Represents (g : G) (w : T.h ≃ₗᵢ[ℝ] T.h) : Prop :=
  ∀ x : T.h, LieAlg.Ad g x.val = (w x).val

/-- Weyl group: image of the normalizer.

For general `SubTor` this is the **full** (possibly disconnected) normalizer
acting on the torus. Root reflection theory for maximal torus when ambient group
is connected. -/
def W : Subgroup (T.h ≃ₗᵢ[ℝ] T.h) :=
  Subgroup.closure {w | ∃ g : G, T.Represents g w}

/-- Action of the Weyl group on the torus. -/
def onS (w : T.W) : T.S →ₜ* T.S :=
  Classical.epsilon fun f ↦ ∀ x : T.h, f (T.exp x) = T.exp (w.val x)

end SubTor

end OAI.LieTheory.Langlands
