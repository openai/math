module

public import OAI.NumberTheory.Langlands.BZ.Blocks
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Jacquet action in rank two
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open Polynomial

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- Jacquet action along the fundamental diagonal. -/
abbrev jacquetTwoAction (π : SmRep (MGL 2 K)) (u : Kˣ) :
    Module.End ℂ (jacquet 1 1 rfl π) :=
  (jacquet 1 1 rfl π).ρ (MGL.scalar (Fin 1) u, 1)

class RankTwo (K : Type) [NontriviallyNormedField K] : Prop where
  jacquet_two_quadratic [LocalFld K] [IsUltrametricDist K]
      {π : SmRep (MGL 2 K)} (hπ : π.Irred)
      {x y : Letter K} (hs : (Irr.ofRep π).support = {x, y}) (u : Kˣ) :
    aeval (jacquetTwoAction π u)
      ((X - C (x.toIrr.central u : ℂ)) * (X - C (y.toIrr.central u : ℂ))) = 0
  jacquet_two_eigenvalue [LocalFld K] [IsUltrametricDist K]
      {π : SmRep (MGL 2 K)} (hπ : π.Irred)
      {x y : Letter K} (hs : (Irr.ofRep π).support = {x, y})
      (hu : x.toSeg.Unlinked y.toSeg) (u : Kˣ) :
    Module.End.HasEigenvalue (jacquetTwoAction π u) (x.toIrr.central u : ℂ)

abbrev AllRankTwo : Prop := ∀ (K : Type) [NontriviallyNormedField K], RankTwo K

export RankTwo (
  jacquet_two_quadratic
  jacquet_two_eigenvalue)

end OAI.NumberTheory.Langlands.BZ
