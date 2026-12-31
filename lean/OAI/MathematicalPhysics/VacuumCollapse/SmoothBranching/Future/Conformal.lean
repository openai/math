module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBase

/-!
# Conformal immersions

These definitions don't require preservation of time orientation. The target can be
a general manifold with a matrix field, not necessarily a spacetime: e.g. a disconnected
or non-time-orientable Lorentzian manifold.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future

@[expose] public section
set_option autoImplicit false

open Set
open scoped ContDiff

/-- Smooth conformal immersion (pointwise positive scale). -/
structure Conformal (M N : Mfd 4) (g : M → Mat 4 4) (h : N → Mat 4 4)
    (U : Set M) (V : Set N) (f : M → N) : Prop where
  isOpen : IsOpen U
  cd : CdOn M N ∞ f U
  mapsTo : MapsTo f U V
  det : ∀ x ∈ U, (jac M N f x).det ≠ 0
  pull : ∀ x ∈ U, ∃ c : ℝ, 0 < c ∧ pull (h (f x)) (jac M N f x) = c ^ 2 • g x

/-- Smooth immersion with constant positive scale. -/
structure Homothety (M N : Mfd 4) (g : M → Mat 4 4) (h : N → Mat 4 4)
    (U : Set M) (V : Set N) (f : M → N) (c : ℝ) : Prop where
  isOpen : IsOpen U
  cd : CdOn M N ∞ f U
  mapsTo : MapsTo f U V
  det : ∀ x ∈ U, (jac M N f x).det ≠ 0
  pos : 0 < c
  pull : ∀ x ∈ U, pull (h (f x)) (jac M N f x) = c ^ 2 • g x

def Immerses (X : Region) (N : Mfd 4) (h : N → Mat 4 4) (V : Set N) : Prop :=
  ∃ f, Conformal X.M N X.g.mat h X.U V f

/-- Immersions both ways. Weaker than conformal equivalence. -/
def Mutual (X Y : Region) : Prop :=
  Immerses X Y.M Y.g.mat Y.U ∧ Immerses Y X.M X.g.mat X.U

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future
