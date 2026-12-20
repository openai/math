module

public import OAI.NumberTheory.BSD.C11.F.Score
public import OAI.NumberTheory.BSD.AG.Widths.Gaussian
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.Data.Matrix.Mul

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11
open scoped Quaternion

variable {ι : Type*}

/-- Two column linear forms `a,b` forming an integral basis,
with dual directions `i,j`. -/
@[ext]
structure Frame2 where
  a : Fin 2 → ℤ
  b : Fin 2 → ℤ
  i : Fin 2 → ℤ
  j : Fin 2 → ℤ
  ai : a ⬝ᵥ i = 1
  aj : a ⬝ᵥ j = 0
  bi : b ⬝ᵥ i = 0
  bj : b ⬝ᵥ j = 1

namespace Frame2
variable (f : Frame2)

/-- First probing direction. -/
def x : Fin 2 → ℝ := fun t => f.i t

/-- Second probing direction. -/
def y : Fin 2 → ℝ := fun t => f.j t

@[simps] def swap : Frame2 :=
  ⟨f.b, f.a, f.j, f.i, f.bj, f.bi, f.aj, f.ai⟩

@[simp] lemma x_swap : f.swap.x = f.y := rfl
@[simp] lemma y_swap : f.swap.y = f.x := rfl
@[simp] lemma swap_swap : f.swap.swap = f := rfl
end Frame2

/-- Doubled theta words on axes `ι`. The generators `FreeAbelianGroup.of u`
for Gaussian channels `u` stand for the *doubled* letters `2 θ(u)`. -/
abbrev Double (ι : Type*) := FreeAbelianGroup (ι → ZI)

/-- Insert a channel along an integral column form. -/
def colZI (a : Fin 2 → ℤ) (u : ι → ZI) : ι × Fin 2 → ZI :=
  fun p => (a p.2) • u p.1

/-- Collapse a two-column channel along an integral direction. -/
def alongZI (i : Fin 2 → ℤ) (u : ι × Fin 2 → ZI) : ι → ZI :=
  fun t => ∑ k, (i k) • u (t,k)

/-- Collapse along a real direction. -/
def alongR (x : Fin 2 → ℝ) (u : ι × Fin 2 → ZI) : ι → ℂ :=
  fun t => ∑ k, (x k) • (u (t,k) : ℂ)

/-- Insert a word along an integral column form. -/
def Double.col (a : Fin 2 → ℤ) : Double ι →+ Double (ι × Fin 2) :=
  FreeAbelianGroup.map (colZI a)

/-- Pure-column word sum for the two forms. -/
def Frame2.pure (f : Frame2) (L K : Double ι) : Double (ι × Fin 2) :=
  Double.col f.a L + Double.col f.b K

@[simp] lemma Frame2.pure_swap (f : Frame2) (L K : Double ι) :
    f.swap.pure L K = f.pure K L :=
  add_comm _ _

@[simp] lemma Double.col_of (a : Fin 2 → ℤ) (u : ι → ZI) :
    Double.col a (.of u) = .of (colZI a u) :=
  FreeAbelianGroup.map_of_apply u

namespace Score
variable (z : ι → ℍ)

/-- Score evaluation as a linear functional. -/
def eval (u : ι → ℂ) : Score ι →ₗ[ℝ] ℝ where
  toFun v := v z u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma eval_apply (u : ι → ℂ) (v : Score ι) : eval z u v = v z u := rfl

/-- Score for single-column doubled words. -/
def test : Double ι →+ (Score ι →ₗ[ℝ] ℝ) :=
  FreeAbelianGroup.lift (fun u : ι → ZI => (2 : ℝ) • eval z (fun t => u t))

lemma test_of (u : ι → ZI) :
    test z (.of u) = (2 : ℝ) • eval z (fun t => u t) :=
  FreeAbelianGroup.lift_apply_of _ _

@[simp] lemma test_of_apply (u : ι → ZI) (v : Score ι) :
    test z (.of u) v = 2 * v z (fun t => u t) := by
  rw [test_of]
  rfl

/-- Score for two-column doubled words. -/
def mixed (x : Fin 2 → ℝ) : Double (ι × Fin 2) →+ (Score ι →ₗ[ℝ] ℝ) :=
  FreeAbelianGroup.lift (fun u => (2 : ℝ) • eval z (alongR x u))

lemma mixed_of (x : Fin 2 → ℝ) (u : ι × Fin 2 → ZI) :
    mixed z x (.of u) = (2 : ℝ) • eval z (alongR x u) :=
  FreeAbelianGroup.lift_apply_of _ _

@[simp] lemma mixed_of_apply (x : Fin 2 → ℝ) (u : ι × Fin 2 → ZI) (v : Score ι) :
    mixed z x (.of u) v = 2 * v z (alongR x u) := by
  rw [mixed_of]
  rfl

end Score
end OAI.NumberTheory.BSD.C11
