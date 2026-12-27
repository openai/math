module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gaussian
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalDegree

/-!
# Cyclotomic characters and Frobenius
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.Common

open scoped BSD.LocalNorm

section Local
variable {F : Type*} [NontriviallyNormedField F] [LocalFld F]

theorem cycMod_localFrob {n : ℕ} [NeZero n] (hn : ‖(n : F)‖ = 1) :
    (cycMod F n (localFrob F)).val = Nat.card (LocalRes F) :=
  cycMod_local_power hn _ (localFrob_spec F)

theorem cyc_localFrob {ℓ : Nat.Primes} (hℓ : ‖(ℓ.val : F)‖ = 1) :
    (cyc F ℓ (localFrob F)).val = Nat.card (LocalRes F) :=
  cyc_local_power hℓ _ (localFrob_spec F)

end Local

section Finite
variable {K : Type} [Field K] [NumberField K] [Places K] (v : FPlace K)

theorem cycMod_arithFrob {n : ℕ} [NeZero n] (hn : ¬v.p.val ∣ n) :
    (cycMod K n v.arithFrob).val = v.q := by
  rw [FPlace.arithFrob, cycMod_loc, cycMod_localFrob (norm_nat_one v hn), v.card_localRes]

theorem cyc_arithFrob {ℓ : Nat.Primes} (h : v.p ≠ ℓ) :
    (cyc K ℓ v.arithFrob).val = v.q := by
  rw [FPlace.arithFrob, cyc_loc, cyc_localFrob (norm_prime_one v h), v.card_localRes]

end Finite

section Gaussian
variable (v : FPlace ℚ)

private theorem four (h : v.p.val ≠ 2) : ¬v.p.val ∣ 4 := by
  intro hd
  have hd' : v.p.val ∣ 2 := v.p.2.dvd_of_dvd_pow (n := 2) hd
  exact h ((Nat.prime_dvd_prime_iff_eq v.p.2 Nat.prime_two).mp hd')

theorem gaussChar_inertia (h : v.p.val ≠ 2) {g : GalAbs ℚ} (hg : g ∈ v.inertia) :
    gaussChar g = 1 := by
  apply Units.ext
  rw [val_gaussChar, cycMod_inertia v (four v h) hg, Units.val_one, Units.val_one, map_one]

theorem inertia_le_gaussSub (h : v.p.val ≠ 2) :
    v.inertia ≤ gaussSub.toSubgroup :=
  fun _ hg ↦ (gaussChar_eq_one _).mp (gaussChar_inertia v h hg)

theorem gaussChar_arithFrob (h : v.p.val ≠ 2) :
    (gaussChar v.arithFrob).val = ZMod.χ₄ v.p.val := by
  rw [val_gaussChar, cycMod_arithFrob v (four v h)]
  rfl

theorem gaussChar_loc_arch (v : IPlace ℚ) {g : GalAbs v.Completion} (hg : g ≠ 1) :
    gaussChar (v.loc g) = -1 := by
  apply Units.ext
  rw [val_gaussChar, cycMod_loc_arch _ _ hg]
  decide

end Gaussian

end BSD.Common

namespace MulChar
open _root_.MulChar

open BSD Common

variable {R : Type*} [CommMonoidWithZero R] {n : ℕ} [NeZero n]
variable (χ : DirichletCharacter R n) (v : FPlace ℚ)

theorem geo_inertia (hn : ¬v.p.val ∣ n) {g : GalAbs ℚ} (hg : g ∈ v.inertia) :
    χ.geo g = 1 := by
  rw [geo_apply, cycMod_inertia v hn hg, inv_one, Units.val_one, map_one]

theorem geo_geomFrob (hn : ¬v.p.val ∣ n) :
    χ.geo v.arithFrob⁻¹ = χ v.p.val := by
  rw [geo_apply, map_inv, inv_inv, cycMod_arithFrob v hn]
  rfl

theorem geo_loc_arch (v : IPlace ℚ) {g : GalAbs v.Completion} (hg : g ≠ 1) :
    χ.geo (v.loc g) = χ (-1) := by
  rw [geo_apply, cycMod_loc_arch _ _ hg]
  simp

theorem geo_isLocallyConstant : IsLocallyConstant χ.geo := by
  let H := χ.geo.toHomUnits
  rw [IsLocallyConstant.iff_isOpen_fiber_apply]
  intro g
  have h : IsOpen {x : GalAbs ℚ | χ.geo (x * g⁻¹) = 1} :=
    (geo_open_ker χ).preimage (continuous_id.mul continuous_const)
  convert h using 1
  ext x
  change (H x).val = (H g).val ↔ (H (x * g⁻¹)).val = (1 : Rˣ).val
  rw [Units.val_inj, Units.val_inj, map_mul, map_inv, mul_inv_eq_one]

theorem geo_continuous [TopologicalSpace R] : Continuous χ.geo :=
  (geo_isLocallyConstant χ).continuous

end MulChar

end OAI.NumberTheory.BirchSwinnertonDyer
