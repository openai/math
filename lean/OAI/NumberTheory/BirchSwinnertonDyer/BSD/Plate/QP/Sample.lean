module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.PathOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.PathF
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Rational
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SampleFil
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SampleGal

/-!
# Compatibility with path symbols over the rationals
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory

open Common TruncPath
open scoped TensorProduct Common.Analytic

namespace QP

variable (X : QP ℚ) [X.AffCurve] (d : ℕ) (a b : X.space.pts ℚ)

abbrev pathRat := X.pathQ d (X.seat a) (X.seat b)

abbrev flagRat := (X.bc incQ).pathF d (cx X.space a)

/-- The base-change equivalence for the fiber of the path cord. -/
abbrev scaleRat (K : Type) [Field K] [CharZero K] :
    K ⊗[ℚ] (X.pathRat d a b).space ≃ₗ[K] RatP X.space K d a b :=
  (isBaseChange ℚ d K (cx X.space a) (cx X.space b)).equiv

theorem pathRat_fil (p) :
    p ∈ X.flagRat d a (cx X.space b) ↔
      (X.scaleRat d a b ℂ).symm p ∈ (X.pathRat d a b).hodge.F 0 := by
  exact impl_pathRat_fil X d a b p

theorem pathRat_gal (ℓ : Nat.Primes) (g : GalAbs ℚ) (p) :
    (X.scaleRat d a b ℚ_[ℓ.val]).symm (galQ X.space d a b ℓ g p) =
      (X.pathRat d a b).gal ℓ g ((X.scaleRat d a b ℚ_[ℓ.val]).symm p) := by
  exact impl_pathRat_gal X d a b ℓ g p

end QP
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
