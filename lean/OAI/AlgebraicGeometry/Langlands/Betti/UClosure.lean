module

public import OAI.AlgebraicGeometry.Langlands.Betti.UAPI
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Concert
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Concrete
import OAI.AlgebraicGeometry.Langlands.Betti.U.Light
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Comparison assembly given analytic/geometric prerequisites. -/

namespace OAI.AlgebraicGeometry.Langlands.Betti

open EtaleTheory CategoryTheory

public noncomputable def spectra [Concrete] [DR.Concert]
    (n : ∀ X : Over (spec ℂ), SS X → Nice (An X)) : Spectra := by
  exact U.picture (DR.Concert.encore _) n

end OAI.AlgebraicGeometry.Langlands.Betti
