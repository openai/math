module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Leg
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Inflate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.InflateBij

/-!
# Galois transport on coefficient extensions

Use `Dia.inflate` to bring a leg back to the scalar extension of rational
cohomology. These maps define flights in the geometric cords.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia

open scoped TensorProduct
open Function

variable {R : Type} [CommRing R] (D : Dia (QP R))

theorem ride_bijective (r : R →+* Qbar) (ℓ : Nat.Primes) :
    Bijective ((D.pt (arch r)).inflate ℚ_[ℓ.val]) :=
  D.inflate_bijective _ _

variable (ℓ : Nat.Primes) (g : GalAbs ℚ) {r s : R →+* Qbar}
variable (h : (placeAlg g).comp r = s)

private theorem exists_taxi :
    ∃ f : ℚ_[ℓ.val] ⊗[ℚ] (D.pt (arch r)).B ℚ →ₗ[ℚ_[ℓ.val]]
          ℚ_[ℓ.val] ⊗[ℚ] (D.pt (arch s)).B ℚ,
      Bijective f ∧ ∀ x, (D.pt (arch s)).inflate _ (f x) =
        D.leg ℓ g h ((D.pt (arch r)).inflate _ x) := by
  let e := LinearEquiv.ofBijective _ (D.ride_bijective s ℓ)
  exact ⟨e.symm.toLinearMap ∘ₗ (D.leg_linear ℓ g h).map ∘ₗ (D.pt _).inflate _,
    e.symm.bijective.comp ((D.leg_bijective ℓ g h).comp (D.ride_bijective r ℓ)),
    fun _ => e.apply_symm_apply _⟩

/-- Galois transport on the coefficient extension. -/
def taxi : ℚ_[ℓ.val] ⊗[ℚ] (D.pt (arch r)).B ℚ →ₗ[ℚ_[ℓ.val]]
    ℚ_[ℓ.val] ⊗[ℚ] (D.pt (arch s)).B ℚ :=
  (D.exists_taxi ℓ g h).choose

theorem taxi_bijective : Bijective (D.taxi ℓ g h) :=
  (D.exists_taxi ℓ g h).choose_spec.1

theorem inflate_taxi (x) :
    (D.pt (arch s)).inflate _ (D.taxi ℓ g h x) =
      D.leg ℓ g h ((D.pt (arch r)).inflate _ x) :=
  (D.exists_taxi ℓ g h).choose_spec.2 x

theorem part_taxi (i x) :
    (((D.pt (arch s)).B ℚ).partLinear ℚ i).baseChange _ (D.taxi ℓ g h x) =
      D.taxi ℓ g h ((((D.pt (arch r)).B ℚ).partLinear ℚ i).baseChange _ x) := by
  apply inflate_injective
  rw [inflate_part, inflate_taxi, inflate_taxi, inflate_part, DG.Hom.part_apply₀]

/-- Galois transport in one degree. -/
@[expose] def taxiN (i : ℤ) :
    ℚ_[ℓ.val] ⊗[ℚ] ((D.pt (arch r)).B ℚ).slice i →ₗ[ℚ_[ℓ.val]]
      ℚ_[ℓ.val] ⊗[ℚ] ((D.pt (arch s)).B ℚ).slice i :=
  (LinearMap.baseChange _ <| ((D.pt _).B ℚ).sliceProjLinear ℚ i) ∘ₗ
  D.taxi ℓ g h ∘ₗ (LinearMap.baseChange _ <| ((D.pt _).B ℚ).sliceIn ℚ i)

theorem incl_taxiN (i x) :
    (((D.pt (arch s)).B ℚ).sliceIn ℚ i).baseChange _ (D.taxiN ℓ g h i x) =
      D.taxi ℓ g h ((((D.pt (arch r)).B ℚ).sliceIn ℚ i).baseChange _ x) := by
  simp only [taxiN, LinearMap.comp_apply]
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, DG.sliceIn_comp_proj,
    part_taxi, ← LinearMap.comp_apply (LinearMap.baseChange _ _),
    ← LinearMap.baseChange_comp, ← DG.sliceIn_comp_proj, LinearMap.comp_assoc,
    DG.proj_comp_sliceIn, LinearMap.comp_id]

theorem inflate_taxiN (i x) :
    (D.pt (arch s)).inflateN _ i (D.taxiN ℓ g h i x) =
      (D.leg ℓ g h).slice i ((D.pt (arch r)).inflateN _ i x) := by
  apply Subtype.ext
  change _ = D.leg ℓ g h ((D.pt (arch r)).inflateN _ i x)
  rw [coe_inflateN, coe_inflateN, incl_taxiN, inflate_taxi]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia
