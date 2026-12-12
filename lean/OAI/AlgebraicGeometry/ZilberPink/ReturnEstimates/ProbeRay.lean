module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Detection
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Subdivide

/-! FlagInterpolation interface. -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard
open OAI.NumberTheory.Transcendence.Groups (FI)

variable [M : World]

abbrev rayIx : Ix := ☆(FI.of (Fin 1))

abbrev rayPt (w : ★ ℂ) : Space rayIx := ☆(ray w)

def FlagInterpolation [Arith M] (u : ★ ℝ) (w : ★ ℂ) : Prop :=
  ∃ v D, Huge v ∧ Subpower v u ∧ Lit v (rayPt w) ∧
    Poly v D ∧ 1 ≤ D ∧ sExp (-D) ≤ cnorm w

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
