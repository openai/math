module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EtaleGal
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stations

/-!
# Legs

We need the ℓ-adic Galois transport between diagram Betti cohomologies
along each Galois edge in a mesh.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open Mesh Function

variable {R V : Type} [CommRing R]

theorem Mesh.Joins.eq {b : V → R →+* Qbar} {v w : V} {g} (h : Joins b v w g) :
    (placeAlg g).comp (b v) = b w :=
  DFunLike.ext _ _ h

namespace Dia

variable (D : Dia (QP R)) (ℓ : Nat.Primes) (g : GalAbs ℚ) {r s : R →+* Qbar}

/-- Galois transport from r to s, h : g r = s. -/
noncomputable def leg (h : (placeAlg g).comp r = s) :
    ((D.pt (arch r)).B ℚ_[ℓ.val]).Hom ((D.pt (arch s)).B ℚ_[ℓ.val]) := by
  subst s
  exact D.gal ℚ_[ℓ.val] r qbarComplex.toRingHom (arch (placeAlg g))

theorem leg_rfl :
    D.leg ℓ g (r := r) rfl =
      D.gal ℚ_[ℓ.val] r qbarComplex.toRingHom (arch (placeAlg g)) := by
  rfl

variable (h : (placeAlg g).comp r = s)

theorem leg_linear : (D.leg ℓ g h).Linear ℚ_[ℓ.val] := by
  subst s
  rw [leg_rfl]
  exact D.gal_linear r qbarComplex.toRingHom (arch (placeAlg g)) ℚ_[ℓ.val]

theorem leg_bijective : Bijective (D.leg ℓ g h) := by
  subst s
  rw [leg_rfl]
  exact D.gal_bijective ..

end Dia
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
