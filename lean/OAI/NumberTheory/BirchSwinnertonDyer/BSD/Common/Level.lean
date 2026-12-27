module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RepArtinDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldFactor
import OAI.NumberTheory.BirchSwinnertonDyer.Decomposition

/-!
# Artin representations from finite levels

Inflation from a representation of a finite Galois group depends on
a choice of embedding. We offer an explicit version `artinWith` and
a default `artin`; the character can always be computed using any embedding.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open scoped ComplexConjugate

namespace BSD.Common

variable {K E : Type} [Field K] [Field E] [Algebra K E] [Normal K E] [FiniteDimensional K E]

namespace FiniteRep

variable (U : FiniteRep ℂ Gal(E/K))

/-- Inflate to an Artin representation with the given embedding. -/
def artinWith (i : E →ₐ[K] AlgebraicClosure K) : ArtinRep K where
  toFiniteRep := U.pull (GalAbs.quotient i).toMonoidHom
  openKer := by
    apply Subgroup.isOpen_mono _ (GalAbs.quotient_openKer i)
    intro g hg
    change GalAbs.quotient i g = 1 at hg
    change U.ρ (GalAbs.quotient i g) = 1
    rw [hg, map_one]

/-- Inflate to an Artin representation with a default embedding. -/
abbrev artin : ArtinRep K := U.artinWith IsAlgClosed.lift

theorem character_artinWith (i : E →ₐ[K] AlgebraicClosure K) (g : GalAbs K) :
    (U.artinWith i).character g = U.character (GalAbs.quotient i g) := rfl

theorem character_artin (i : E →ₐ[K] AlgebraicClosure K) (g : GalAbs K) :
    U.artin.character g = U.character (GalAbs.quotient i g) := by
  obtain ⟨σ, hσ⟩ := GalAbs.quotient_conj IsAlgClosed.lift i
  rw [artin, character_artinWith, hσ]
  exact U.ρ.char_conj ..

end FiniteRep

namespace Irr

variable (r : Irr Gal(E/K))

/-- Inflate the chosen model to an Artin representation. -/
def artin : ArtinRep K := (FiniteRep.of r.rep).artin

@[simp] theorem dim_artin : r.artin.dim = r.d := by
  change Module.finrank ℂ (Fin r.d → ℂ) = _
  simp

theorem character_artin (i : E →ₐ[K] AlgebraicClosure K) (g : GalAbs K) :
    r.artin.character g = r.char (GalAbs.quotient i g) :=
  ((FiniteRep.of r.rep).character_artin i g).trans (congrFun r.character_rep _)

@[simp] theorem character_artin_star (g : GalAbs K) :
    (star r).artin.character g = conj (r.artin.character g) := by
  simp [character_artin _ IsAlgClosed.lift]

@[simp] theorem character_artin_one (g : GalAbs K) :
    (1 : Irr Gal(E/K)).artin.character g = 1 := by
  simp [character_artin _ IsAlgClosed.lift]

end Irr

namespace ArtinRep

variable [CharZero K]

theorem exists_artin (A : ArtinRep K) :
    ∃ (L : FiniteGaloisIntermediateField K (AlgebraicClosure K))
      (U : FiniteRep ℂ Gal(L/K)), A = U.artin := by
  rcases A with ⟨⟨V, ρ⟩, hρ⟩
  obtain ⟨L, hL⟩ := GalAbs.exists_quotient_ker_le ρ.ker hρ
  let i : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  rw [GalAbs.quotient_ker_eq _ i] at hL
  obtain ⟨τ, rfl⟩ := exists_factor_of_surjective (GalAbs.quotient i).toMonoidHom
    (GalAbs.quotient_surjective i) ρ hL
  exact ⟨L, FiniteRep.of τ, rfl⟩

/-- Decomposition into irreducibles of a finite Galois group. -/
theorem decompose (A : ArtinRep K) :
    ∃ (L : FiniteGaloisIntermediateField K (AlgebraicClosure K))
      (m : Irr Gal(L/K) → ℕ), ∀ g, A.character g =
        ∑ r, (m r : ℂ) * r.artin.character g := by
  obtain ⟨L, U, rfl⟩ := A.exists_artin
  refine ⟨L, fun r => r.mult U.ρ, fun g => ?_⟩
  simp_rw [Irr.character_artin _ L.val, FiniteRep.character_artin _ L.val]
  exact Irr.decompose U.ρ _

end ArtinRep

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer
