module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Dual group and Frobenius coset

We use a source-indexed convention for coset elements: `x σ` goes from
`σ` to `θ σ`, in other words denotes `d (θ σ)` if `x = d θ`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

/-- Square matrices. -/
abbrev Sq (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R

/-- Invertible matrices. -/
abbrev InvMat (n : ℕ) (R : Type) [CommRing R] := (Sq n R)ˣ

/-- Points of the dual group (or of the coset, in our source-indexed convention). -/
abbrev D (n : ℕ) (E : Type) (R : Type) [CommRing R] := E → InvMat n R

variable {n : ℕ} {R S E : Type} [CommRing R] [CommRing S]

/-- Apply a ring hom to an invertible matrix. -/
def mapInvMat (f : R →+* S) : InvMat n R →* InvMat n S :=
  Units.map f.mapMatrix.toMonoidHom

/-- Base change on points. -/
def mapD (f : R →+* S) : D n E R →* D n E S where
  toFun g σ := mapInvMat f (g σ)
  map_one' := funext fun _ => map_one (mapInvMat f)
  map_mul' _ _ := funext fun _ => map_mul (mapInvMat f) _ _

variable {G : Type} [Group G] (θ : Equiv.Perm E)

/-- Conjugation `x ↦ g x g⁻¹` on the Frobenius coset. -/
def twist (g x : E → G) (σ : E) : G :=
  g (θ σ) * x σ * (g σ)⁻¹

/-- Arrow action on `E × G`. -/
def skew (x : E → G) : Equiv.Perm (E × G) where
  toFun y := (θ y.1, x y.1 * y.2)
  invFun y := (θ.symm y.1, (x (θ.symm y.1))⁻¹ * y.2)
  left_inv _ := by simp
  right_inv _ := by simp

/-- `k`th coset power (from `σ` to `θ ^ k σ`). -/
def travel (x : E → G) (k : ℤ) (σ : E) : G :=
  ((skew θ x ^ k) (σ, 1)).2

/-- Composite around the orbit, at index `σ`. -/
def around (x : E → G) (σ : E) : G :=
  travel θ x (Function.minimalPeriod θ σ) σ

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
