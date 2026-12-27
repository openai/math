module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalGalois
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.RamificationDefs

/-!
# Local ramification filtrations

At a finite extension of a local field define lower groups by congruences
on the ring of integers; pass to upper numbering as before. At the algebraic
closure define upper groups by testing on every finite Galois extension.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

variable (F : Type*) [NontriviallyNormedField F] [LocalFld F]

section

variable (E : Type*) [NormedField E] [NormedAlgebra F E] [IsUltrametricDist E]
    [Algebra.IsAlgebraic F E]

omit [IsUltrametricDist E] in
lemma norm_gal_apply (σ : Gal(E/F)) (x : E) : ‖σ x‖ = ‖x‖ := by
  rw [NormedAlgebra.norm_eq_spectralNorm F, NormedAlgebra.norm_eq_spectralNorm F]
  exact (spectralNorm_eq_of_equiv σ x).symm

/-- Action of the Galois group on the integers. -/
@[instance_reducible] def galIntAction : MulSemiringAction Gal(E/F) (LocalInt E) where
  smul σ x := ⟨σ x, (norm_gal_apply F E σ x).trans_le x.2⟩
  mul_smul _ _ _ := rfl
  one_smul _ := rfl
  smul_zero σ := Subtype.ext (map_zero σ)
  smul_one σ := Subtype.ext (map_one σ)
  smul_add σ x y := Subtype.ext (map_add σ (x : E) (y : E))
  smul_mul σ x y := Subtype.ext (map_mul σ (x : E) (y : E))

/-- Lower ramification groups at a finite level. -/
def localLower (i : ℕ) : Subgroup Gal(E/F) :=
  letI := galIntAction F E
  (IsLocalRing.maximalIdeal (LocalInt E) ^ (i+1)).inertia _

/-- Upper ramification groups at a finite level. -/
def localUpperOver (r : ℝ) : Subgroup Gal(E/F) :=
  Common.Herbrand.upper (localLower F E) r

end

open scoped LocalNorm

/-- Absolute upper ramification groups. -/
def localUpper (r : ℝ) : Subgroup (GalAbs F) :=
  ⨅ L : FiniteGaloisIntermediateField F (AlgebraicClosure F),
    (localUpperOver F L r).comap (GalAbs.quotient L.val).toMonoidHom

/-- Absolute wild inertia. -/
def localWild : Subgroup (GalAbs F) :=
  ⨅ L : FiniteGaloisIntermediateField F (AlgebraicClosure F),
    (localLower F L 1).comap (GalAbs.quotient L.val).toMonoidHom

lemma mem_localUpper (r : ℝ) (σ : GalAbs F) :
    σ ∈ localUpper F r ↔ ∀ L : FiniteGaloisIntermediateField F (AlgebraicClosure F),
      GalAbs.quotient L.val σ ∈ localUpperOver F L r :=
  Subgroup.mem_iInf

lemma mem_localWild (σ : GalAbs F) :
    σ ∈ localWild F ↔ ∀ L : FiniteGaloisIntermediateField F (AlgebraicClosure F),
      GalAbs.quotient L.val σ ∈ localLower F L 1 :=
  Subgroup.mem_iInf

/-- Absolute upper ramification groups at a finite place of a number field. -/
def FPlace.absUpper {K : Type} [Field K] [NumberField K] [Places K]
    (v : FPlace K) (r : ℝ) : Subgroup (GalAbs K) :=
  (localUpper v.Completion r).map v.loc.toMonoidHom

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
