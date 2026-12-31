module

public import OAI.NumberTheory.Langlands.ArtinAPI
public import OAI.NumberTheory.Langlands.ExplicitArtinDefs
public import OAI.NumberTheory.Langlands.EulerData.ExplicitEuler
public import OAI.NumberTheory.Langlands.AbsGal.ResAlg

/-!
# Explicit formulae at finite Galois level
-/

public section

open NumberField
open scoped ContDiff
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

class FiniteArtinTheory : Prop where
  explicit {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
      (P : Param Gal(K/ℚ)) (i : K →ₐ[ℚ] AlgClosure ℚ) :
    IsArtinExplicit P.char (artinEuler (P.comp (AbsGal.res i)) 1).explicit
  hecke {F : Type} [Field F] [NumberField F] {χ : HeckeChar F} (hχ : IsOfFinOrder χ) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsGalois ℚ K)
      (l : List (UDual Gal(K/ℚ))),
      ∀ h, ContDiff ℝ ∞ h → HasCompactSupport h →
        χ.euler.trace h = (l.map fun ρ ↦ (artinExplicit ρ.char).trace h).sum

end OAI.NumberTheory.Langlands
