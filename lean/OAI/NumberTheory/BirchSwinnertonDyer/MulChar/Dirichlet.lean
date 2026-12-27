module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CycloDefs
public import Mathlib.NumberTheory.DirichletCharacter.Basic

/-!
# Geometric Dirichlet characters

Turn a Dirichlet character into an absolute Galois character over ℚ via the inverse
cyclotomic character. The inverse convention means `geo` takes the value `χ(p)` at
geometric Frobenius for `p ∤ n`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open BSD.Common

namespace MulChar
open _root_.MulChar

local instance (priority := 2000) (K : Type*) [Field K] : Algebra K (AlgebraicClosure K) :=
  inferInstance


local notation "G" => Gal(AlgebraicClosure ℚ/ℚ)

variable {R : Type*} [CommMonoidWithZero R] {n : ℕ} [NeZero n]

/-- Geometric Galois character associated with a Dirichlet character. -/
def geo (χ : DirichletCharacter R n) : G →* R where
  toFun g := χ ((cycMod ℚ n g)⁻¹ : (ZMod n)ˣ)
  map_one' := by simp
  map_mul' g h := by simp [mul_comm]

theorem geo_apply (χ : DirichletCharacter R n) (g : G) :
    χ.geo g = χ ((cycMod ℚ n g)⁻¹ : (ZMod n)ˣ) := rfl

theorem geo_open_ker (χ : DirichletCharacter R n) :
    IsOpen (χ.geo.ker : Set G) := by
  refine χ.geo.ker.isOpen_of_mem_nhds (Filter.mem_of_superset
    ((cycMod_open_ker ℚ n).mem_nhds (cycMod ℚ n).ker.one_mem) ?_)
  intro g hg
  change cycMod ℚ n g = 1 at hg
  change χ.geo g = 1
  simp [geo_apply,hg]

end MulChar

end OAI.NumberTheory.BirchSwinnertonDyer
