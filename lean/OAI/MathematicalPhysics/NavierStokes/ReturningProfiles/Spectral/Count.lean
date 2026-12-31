module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import OAI.Analysis.NormEstimates.ScopedInstances
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Counting eigenvalues

`count M k` is the number of complex eigenvalues in the high region
(`Cut.high` on modulus), with algebraic multiplicities.
We take the dimension of the sum of their generalized eigenspaces.
Used when this sum is finite-dimensional (`CountFinite`).

For complexification we realize a pair (real and imaginary parts `x, y`)
as the real-linear map `z ↦ z.re • x - z.im • y`,
with the operator norm (one of the standard complexification norms).
This model lets us inherit Banach space instances readily.
-/

open scoped OAI.Analysis.NormEstimates

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Spectral
open scoped Analysis.NormEstimates.FastNormed

inductive Cut where
  | all
  | plus

def Cut.high (k : Cut) (r : ℝ) : Prop :=
  match k with
  | .all => 1 ≤ r
  | .plus => 1 < r

variable {X : Type*} [NormedAddCommGroup X]

def highSpace [NormedSpace ℂ X] (M : X →L[ℂ] X) (k : Cut) : Submodule ℂ X :=
  ⨆ z : ℂ, ⨆ (_ : k.high ‖z‖), Module.End.maxGenEigenspace M.toLinearMap z

variable [NormedSpace ℝ X]

/-- Complexification (`x + i y` acts by returning the real part
after multiplication by a complex input). -/
def CX (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :=
  ℂ →L[ℝ] X

namespace CX

instance : NormedAddCommGroup (CX X) := inferInstanceAs (NormedAddCommGroup (ℂ →L[ℝ] X))
instance : NormedSpace ℝ (CX X) := inferInstanceAs (NormedSpace ℝ (ℂ →L[ℝ] X))

instance [CompleteSpace X] : CompleteSpace (CX X) :=
  inferInstanceAs (CompleteSpace (ℂ →L[ℝ] X))

def clm (x : CX X) : ℂ →L[ℝ] X := x

@[ext] theorem ext {x y : CX X} (h : ∀ z, x.clm z = y.clm z) : x = y :=
  ContinuousLinearMap.ext h

instance : SMul ℂ (CX X) :=
  ⟨fun z x => x.clm.comp (z • (1 : ℂ →L[ℝ] ℂ))⟩

theorem clm_zero (z : ℂ) : (0 : CX X).clm z = 0 := rfl
theorem clm_add (x y : CX X) (z : ℂ) : (x + y).clm z = x.clm z + y.clm z := rfl
theorem clm_smul (z : ℂ) (x : CX X) (w : ℂ) : (z • x).clm w = x.clm (z * w) := rfl

instance : Module ℂ (CX X) where
  smul_zero z := ext fun _ => rfl
  smul_add z x y := ext fun _ => rfl
  one_smul x := ext fun _ => by rw [clm_smul, one_mul]
  mul_smul z w x := ext fun _ => by rw [clm_smul, clm_smul, clm_smul, mul_comm z, mul_assoc]
  zero_smul x := ext fun _ => by rw [clm_smul, clm_zero, zero_mul, map_zero]
  add_smul z w x := ext fun _ => by rw [clm_smul, add_mul, map_add]; rfl

instance : NormedSpace ℂ (CX X) where
  norm_smul_le z x := by
    refine (x.clm.opNorm_comp_le _).trans ?_
    rw [mul_comm]
    rw [norm_smul, norm_one, mul_one]
    exact le_rfl

end CX

/-- Complexification of a bounded real-linear operator. -/
def cx (M : X →L[ℝ] X) : CX X →L[ℂ] CX X :=
  let m : CX X →ₗ[ℂ] CX X :=
    { toFun := fun x => M.comp x.clm
      map_add' := fun x y => CX.ext fun z => M.map_add (x.clm z) (y.clm z)
      map_smul' := fun _ _ => CX.ext fun _ => rfl }
  m.mkContinuous ‖M‖ (fun x => M.opNorm_comp_le x.clm)

def CountFinite (M : X →L[ℝ] X) (k : Cut) : Prop :=
  FiniteDimensional ℂ (highSpace (cx M) k)

def count (M : X →L[ℝ] X) (k : Cut) : ℕ :=
  Module.finrank ℂ (highSpace (cx M) k)

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Spectral
