module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryQP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Topology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Basic
public import Mathlib.Analysis.Complex.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Artin.Geometry

/-!
# Étale-local vanishing
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory BSD Common
open scoped Analytic

namespace BSD.Plate.QP

open Sing

variable {K : Type} [Field K] [IsAlgClosed K]
  {M : Type} [AddCommGroup M] [Finite M]

/-- Positive cohomology observed at σ vanishes étale locally at every point,
even observed at τ. -/
theorem erase (X : QP K) (σ τ : K →+* ℂ) (x : X.space.pt τ)
    (c : Betti (X.space.pt σ) M)
    {n : ℤ} (hn : 0 < n) (hc : (Betti (X.space.pt σ) M).Deg n c) :
    ∃ (Y : QP K) (f : Y ⟶ X), Etale f.hom.scheme.left ∧
      x ∈ Set.range (f.hom.app τ) ∧ bPull (f.hom.continuous_app σ) M c = 0 := by
  exact Artin.erase X σ τ x c hn hc

end BSD.Plate.QP

end OAI.NumberTheory.BirchSwinnertonDyer
