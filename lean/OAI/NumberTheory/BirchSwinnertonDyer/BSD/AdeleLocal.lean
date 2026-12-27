module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic
public import Mathlib.RingTheory.Norm.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.LocalLattice

/-! Local norm index theorem for a cyclic extension, via Herbrand quotient. -/
public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

theorem local_cyclic_norm_index (F L : Type)
    [NontriviallyNormedField F] [NontriviallyNormedField L]
    [LocalFld F] [LocalFld L] [NormedAlgebra F L]
    [FiniteDimensional F L] [IsGalois F L] [IsCyclic Gal(L/F)] :
    (Units.map (Algebra.norm F (S := L))).range.index = Module.finrank F L := by
  exact CFT.local_index F L

/-- Galois-equivariant injection with finite cokernel. -/
theorem exists_local_units_lattice (p : ℕ) [Fact p.Prime] (F L : Type)
    [NontriviallyNormedField F] [NontriviallyNormedField L]
    [LocalFld F] [LocalFld L] [NormedAlgebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    [NormedAlgebra ℚ_[p] F] [FiniteDimensional ℚ_[p] F] :
    ∃ e : (Gal(L/F) → Fin (Module.finrank ℚ_[p] F) → ℤ_[p]) × ℤ →+ Additive Lˣ,
    Function.Injective e ∧ e.range.index ≠ 0 ∧
    ∀ (g : Gal(L/F)) y m,
      (e ((fun h => y (g⁻¹ * h)), m)).toMul = g • (e (y, m)).toMul := by
  exact CFT.local_units_lattice F L p

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
