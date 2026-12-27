module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.SignedOrder
public import OAI.NumberTheory.BirchSwinnertonDyer.Inflate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Level
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.ArtinSigned

/-!
# Invariance of Artin orders under inflation
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
open Common

variable {K L : Type}
  [Field K] [NumberField K] [IsGalois ℚ K]
  [Field L] [NumberField L] [IsGalois ℚ L]

theorem signedOrder_character {r : Irr Gal(K/ℚ)} {r' : Irr Gal(L/ℚ)}
    (h : ∀ g, r.artin.character g = r'.artin.character g) :
    signedOrder r = signedOrder r' := by
  exact Impl.signedOrder_character h

theorem signedOrder_inflate (φ : Gal(L/ℚ) →* Gal(K/ℚ)) (hφ : Function.Surjective φ)
    (i : K →ₐ[ℚ] L) (h : ∀ σ x, i (φ σ x) = σ (i x)) (r : Irr Gal(K/ℚ)) :
    signedOrder (r.inflate φ hφ) = signedOrder r := by
  let j : L →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  apply signedOrder_character
  intro g
  rw [Irr.character_artin _ j, Irr.character_artin _ (j.comp i), Irr.char_inflate]
  congr 1
  ext x
  apply (j.comp i).injective
  exact ((congrArg j (h _ x)).trans (GalAbs.quotient_apply j g (i x))).trans
    (GalAbs.quotient_apply (j.comp i) g x).symm

theorem mult_inflate (φ : Gal(L/ℚ) →* Gal(K/ℚ)) (hφ : Function.Surjective φ)
    (i : K →ₐ[ℚ] L) (h : ∀ σ x, i (φ σ x) = σ (i x))
    (r : Irr Gal(K/ℚ)) (y : ℝ) :
    mult (r.inflate φ hφ) y = mult r y := by
  rw [mult, mult, signedOrder_inflate φ hφ i h]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1
