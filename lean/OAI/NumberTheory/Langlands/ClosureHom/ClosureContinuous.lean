module

public import OAI.NumberTheory.Langlands.RingHom.Continuous
public import OAI.NumberTheory.Langlands.ArchClosure
public import OAI.NumberTheory.Langlands.GaloisMap

/-!
# Isometries on algebraic closures over continuous maps
-/

public section

namespace OAI.NumberTheory.Langlands.ClosureHom

open Analysis.Langlands Langlands

variable {K L : Type} [NontriviallyNormedField K] [NontriviallyNormedField L]
    [LocalFld K] [LocalFld L]

theorem isometry_bar (f : ClosureHom K L) (hf : Continuous f.base) :
    Isometry f.bar := by
  let := normedAlgebraOfIsometry ((algebraMap L (AlgClosure L)).comp f.base)
    ((isometry_algebraMap _ _).comp (f.base.isometry_of_continuous_local hf))
  let g : AlgClosure K →ₐ[K] AlgClosure L := { f.bar with commutes' := f.commutes }
  exact isometry_of_isAlgebraic g

end OAI.NumberTheory.Langlands.ClosureHom
