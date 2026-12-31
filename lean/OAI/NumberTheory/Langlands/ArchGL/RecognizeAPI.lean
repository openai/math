module

public import OAI.NumberTheory.Langlands.Param
public import OAI.NumberTheory.Langlands.Param.ArchGammaDefs
public import OAI.NumberTheory.Langlands.LocalChar
public import OAI.NumberTheory.Langlands.UnitaryDefs
public import OAI.NumberTheory.Langlands.Arch.ArchWhittakerBasic
public import OAI.NumberTheory.Langlands.ArchRS.Gamma

/-!
# Recognition by character twists: interface

Comparison of archimedean gamma factors for tempered pairs.
And recognition of a unitary generic representation from a match of its character-twisted
gamma divisors against those of a bounded parameter.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArchGL

open Langlands

open Langlands.ArchRS

/-- The correspondence preserves gamma factors. -/
class GammaComparison : Prop where
  pair {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      {n m : ℕ} {π : HilbDual (MGL n K)} {τ : HilbDual (MGL m K)} {P Q} :
    π.ArchRec P → τ.ArchRec Q → pairGamma π τ = (P * Q).archGamma

/-- Recognition criterion. -/
class Recognition : Prop where
  of_gamma {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
      {n : ℕ} (π : HilbDual (MGL n K)) (hπ : Arch.Generic π.rep)
      (P : Param (LocalWeil K)) (hu : P.Unitary) (hd : P.dim = n)
      (h : ∀ (χ : LocalChar K) (hχ : χ.IsUnitary) (s : ℂ),
        (pairGamma (m := 1) (π.detTwist χ hχ) .trivial).ord s =
        (P * χ.toParam).archGamma.ord s) :
    π.ArchRec P

end OAI.NumberTheory.Langlands.ArchGL
