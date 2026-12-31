module

public import OAI.NumberTheory.Langlands.ArtinTwist
public import OAI.NumberTheory.Langlands.LowerArtin.ArtinFactors
public import OAI.NumberTheory.Langlands.FiniteArtinTheory.FiniteArtinAPI
import OAI.NumberTheory.Langlands.ArtinBasic
import OAI.NumberTheory.Langlands.ArtinClosure
import OAI.NumberTheory.Langlands.FiniteArtinClosure
import OAI.NumberTheory.Langlands.LocalReciprocityClosure
import OAI.NumberTheory.Langlands.Explicit.Recurrence

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open Langlands

variable {F : Type} [Field F] [NumberField F]

/-- P1 uni:hecke. -/
theorem artin_twist (P : Param (AbsGal F)) (χ : HeckeChar F) (hχ : χ.IsUnitary) :
    ArtinTwistConclusion P χ := by
  have := artinTheory
  have := Explicit.recurrence
  exact ArtinTheory.artinTwist P χ hχ

open Langlands.LowerArtin

/-- Bridge to lower-group convention: finite model exists (and
`artinExponent_lower` shows the formula at every such model). -/
theorem artin_finite (P : Param (AbsGal F)) (χ : HeckeChar F) (v : FinPlace F) :
    HasFactor (artinLocal P χ v.toPlace) (χ.localComponent v.toPlace (uniformizer v.Comp))
    := by
  have := localReciprocity
  exact local_factor ..

/-- Bridge between explicit data used for P1 wave statement and the completion
treated in `artin_twist`: any inflation works. -/
theorem artinExplicit_eq [IsGalois ℚ F] (X : FRep ℂ Gal(F/ℚ)) (i : F →ₐ[ℚ] AlgClosure ℚ) :
    let P := (X.toParam (fun _ _ ↦ continuous_of_discreteTopology)).comp (AbsGal.res i)
    artinExplicit X.char = (artinEuler P 1).explicit := by
  have := finiteArtinTheory
  exact (FiniteArtinTheory.explicit
    (X.toParam (fun _ _ ↦ continuous_of_discreteTopology)) i).artinExplicit_eq

end OAI.NumberTheory.Langlands
