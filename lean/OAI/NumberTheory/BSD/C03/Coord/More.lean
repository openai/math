module

public import OAI.NumberTheory.BSD.C03.Coord.Here
public import OAI.NumberTheory.BSD.C03.Lit.Matrix
import OAI.NumberTheory.BSD.C03.Lit.Budget

/-! # Some more basic API (scalar action definition, place normalizations) -/

public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC.Coord
open Lit Space

variable {A : AC} [A.Tensor] {Ω : Amb} (c : A.Coord Ω)
variable {s t : ℕ+ → ℂ}

/-- Generic scalar action. Only specified for good scalars
(i.e., giving a good scalar matrix on `Space.unit`). -/
def scalar (s : ℕ+ → ℂ) : A.G.unit ⟶ₒ A.G.unit :=
  c.unitIso.fiber.hom ∘ₒ c.map (.scalar .unit s) ∘ₒ c.unitIso.fiber.symm.hom

theorem scalar_def (s : ℕ+ → ℂ) :
    c.scalar s = c.unitIso.fiber.hom ∘ₒ c.map (.scalar .unit s) ∘ₒ c.unitIso.fiber.symm.hom := by
  rw [scalar]

@[simp] theorem scalar_one : c.scalar 1 = A.G.unit.id := by
  rw [scalar_def, Mat.scalar_one, c.map_one]
  exact Hom.ext c.unitIso.fiber.apply_symm_apply

theorem scalar_add (hs : (Mat.scalar .unit s).Good Ω) (ht : (Mat.scalar .unit t).Good Ω) :
    c.scalar (s+t) = c.scalar s + c.scalar t := by
  rw [scalar_def, scalar_def, scalar_def, Mat.scalar_add, c.map_add hs ht]
  ext; simp

theorem scalar_mul (hs : (Mat.scalar .unit s).Good Ω) (ht : (Mat.scalar .unit t).Good Ω) :
    c.scalar (s*t) = c.scalar s ∘ₒ c.scalar t := by
  rw [scalar_def, scalar_def, scalar_def, ← Mat.scalar_mul_scalar, c.map_mul hs ht]
  ext; simp [Iso.hom_apply]

variable [c.HasPlaces]
@[simp] theorem n_place (p : Option Nat.Primes) : (c.place p).n = 1 :=
  (c.n_here _).trans (Budget.degree_rat p)

@[simp] theorem n_loc {F : Amb} [NumberField F] {p : Option Nat.Primes}
    (v : Spot F p) (h : F ≤ Ω) :
    (c.loc v h).n = v.weight :=
  (c.n_here _).trans (v.degree_budget h)

end OAI.NumberTheory.BSD.AC.Coord
