module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cohomology
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Semilinear Lefschetz

Consequences expected of the étale cohomology on a smooth proper variety
over algebraically closed Ω. Here `σ` is *inverse* Frobenius. The self-map
lies over `sp σ`, so fixed points are understood in a semilinear sense.
The reduction is to compose with absolute Frobenius to obtain a morphism
over Ω.
-/

@[expose] public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var

open CategoryTheory Filter

set_option autoImplicit false

variable {Ω : Type} [Field Ω]

abbrev Semifixed (X : Var Ω) (σ : Ω →+* Ω) (h : X.obj.left ⟶ X.obj.left) :=
  {x : spec Ω ⟶ X.obj.left //
    x ≫ X.obj.hom = 𝟙 _ ∧ x ≫ h = sp σ ≫ x}

variable [Cohomology] (l : ℕ) [Fact l.Prime]

def Enough (X : Var Ω) (s : Finset ℕ) : Prop :=
  ∀ i, i ∉ s → Subsingleton (Cohomology.space l i X.obj.left)

structure SemiResult (p n : ℕ) (X : Var Ω) (σ : Ω →+* Ω)
    (h : X.obj.left ⟶ X.obj.left) : Prop where
  finite : Finite (X.Semifixed σ h)
  trace (s : Finset ℕ) (hs : X.Enough l s) :
    (∑ i ∈ s, (-1)^i * LinearMap.trace _ _ (((H l i).map h.op).hom)) =
      Nat.card (X.Semifixed σ h)
  pair (hh : IsIso h) {L : Type} [Field L] [Algebra ℚ_[l] L]
      (i : ℕ) (z : L)
      (hz : Module.End.HasEigenvalue (((H l i).map h.op).hom.baseChange L) z) :
    ∃ (d j : ℕ) (w : L), i + j = 2*d ∧
      Module.End.HasEigenvalue (((H l j).map h.op).hom.baseChange L) w ∧
      z * w = ((p : L)^n)^d

class SemilinearLefschetz : Prop where
  eventually_enough {Ω : Type} [Field Ω] [IsAlgClosed Ω]
      (l : ℕ) [Fact l.Prime] [NeZero (l : Ω)] (X : Var Ω) :
    ∀ᶠ s : Finset ℕ in atTop, X.Enough l s
  formula {Ω : Type} [Field Ω] [IsAlgClosed Ω]
      (l : ℕ) [Fact l.Prime] [NeZero (l : Ω)]
      (p n : ℕ) [Fact p.Prime] [CharP Ω p] (hn : 0 < n)
      (σ : Ω →+* Ω) (hσ : ∀ x, (σ x) ^ (p^n) = x)
      (X : Var Ω) (h : X.obj.left ⟶ X.obj.left)
      (over : h ≫ X.obj.hom = X.obj.hom ≫ sp σ) :
    X.SemiResult l p n σ h

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var
