module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Kato
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Axis
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Removal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PatchEll
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Warp
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius

/-!
Regularity and unramifiedness for Euler factors on the branch
(including auxiliary twists).
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch Brand
open Nat (Primes)
open scoped PowerSeries.WithPiTopology

variable (E : EC ℚ) {p q : Primes} (τ : Branch p)

lemma token_not_dvd (hne : q ≠ p) : ¬ (p.val : Λ p) ∣ E.token p (wind τ) q := by
  have h : Rich p (wind τ (ratPlace q).arithFrob) :=
    rich_char_nat τ _ q.prop.one_lt _ (cyc_arithFrob (ratPlace q) hne)
  exact h.eval₂_of_coeff (P := E.localPoly p q) (i := 0)
    (by rw [coeff_zero_localPoly]; exact isUnit_one)

lemma fare_not_dvd (S : Finset Primes) : ¬ (p.val : Λ p) ∣ E.fare p (wind τ) S := by
  rw [fare_def, (vertical_prime p).dvd_finsetProd_iff]
  rintro ⟨q,hq,h⟩
  exact E.token_not_dvd τ (Finset.mem_erase.mp hq).1 h

lemma fare_ne (S : Finset Primes) : E.fare p (wind τ) S ≠ 0 :=
  fun e => E.fare_not_dvd τ S (e ▸ dvd_zero _)

variable (m : Finset Primes) {n : Finset Primes}

lemma trim_fare (S : Finset Primes) :
    trim p m (E.fare p (gust τ m) S) = E.fare p (wind τ) S :=
  E.map_fare _ _ _ _ (trim_gust τ)

lemma aug_fare (S : Finset Primes) (h : n ⊆ m) :
    aug p h (E.fare p (gust τ m) S) = E.fare p (gust τ n) S :=
  E.map_fare _ _ _ _ (aug_gust τ h)

lemma fare_regular (S : Finset Primes) : IsRegular (E.fare p (gust τ m) S) :=
  vertical_regular p m (by rw [trim_fare]; exact E.fare_not_dvd τ S)

lemma token_regular (hne : q ≠ p) : IsRegular (E.token p (gust τ m) q) := by
  rw [← E.fare_singleton _ hne]
  exact E.fare_regular τ m _

lemma aug_token (hne : q ≠ p) (h : n ⊆ m) :
    aug p h (E.token p (gust τ m) q) = E.token p (gust τ n) q := by
  rw [← E.fare_singleton _ hne, aug_fare, E.fare_singleton _ hne]

lemma trim_token (hne : q ≠ p) :
    trim p m (E.token p (gust τ m) q) = E.token p (wind τ) q := by
  rw [← E.fare_singleton _ hne, trim_fare, E.fare_singleton _ hne]

lemma regular_gust_map {x : ℤ_[p]} (hx : x ≠ 0) :
    IsRegular (algebraMap _ (A p m) x) := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] (Λ p) (A p m)]
  exact scalar_regular p m ((map_ne_zero_iff _ PowerSeries.C_injective).mpr hx)

lemma wheel_token (hne : q ≠ p) (hd : E.degree q = 2)
    {R : Type} [CommRing R] [Algebra ℤ_[p] R] (χ : Γ →* R) :
    wheel (E.cof.act p) q (algebraMap ℤ_[p] R) χ = E.token p χ q :=
  E.wheel_eq hne hd _ _

section
variable (p)

lemma compactT2 : CompactSpace (A p m) ∧ T2Space (A p m) := by
  let B := (Module.Free.chooseBasis (Λ p) (A p m)).equivFun
  let e : A p m ≃ₜ _ :=
    { B.toEquiv with
        continuous_toFun := IsModuleTopology.continuous_of_linearMap B.toLinearMap
        continuous_invFun := IsModuleTopology.continuous_of_linearMap B.symm.toLinearMap }
  have := Brand.compact p
  exact ⟨e.symm.compactSpace, e.symm.t2Space⟩

lemma continuous_gust_scalar : Continuous (algebraMap ℤ_[p] (A p m)) := by
  rw [IsScalarTower.algebraMap_eq ℤ_[p] (Λ p) (A p m)]
  exact (continuous_scalar p m).comp PowerSeries.WithPiTopology.continuous_C

lemma continuous_trim : Continuous (trim p m) := by
  let f : A p m →ₐ[Λ p] Λ p := {trim p m with commutes' := trim_scalar p m}
  exact IsModuleTopology.continuous_of_linearMap f.toLinearMap

lemma continuous_aug (h : n ⊆ m) : Continuous (aug p h) := by
  let f : A p m →ₐ[Λ p] A p n := {aug p h with commutes' := aug_scalar p h}
  exact IsModuleTopology.continuous_of_linearMap f.toLinearMap

end

open Filter

variable {E τ m} {z : Γ → E.cofShape → A p m} {S : Finset Primes}

lemma Eligible.outside (hs : E.Eligible p S) (hq : q ∉ S) : q ≠ p :=
  fun e => hq (e ▸ hs.mem)

lemma Eligible.quiet_gust (hs : E.Eligible p S) (hm : m ⊆ S)
    (hz : Law (E.gear p (gust τ m)) z) (hc : Continuous z) :
    Quiet S z 0 := by
  have := (compactT2 p m).2
  refine E.quiet_of_wheel p _ hs.mem (continuous_gust_scalar p m)
    (hs.ready_gust τ hm).quiet ?_ hz hc
  intro q hq
  rw [E.wheel_token (hs.outside hq) (hs.degree q hq)]
  exact E.token_regular τ m (hs.outside hq)

lemma Eligible.quiet_wind (hs : E.Eligible p S) {w : Γ → E.cofShape → Λ p}
    (hz : Law (E.gear p (wind τ)) w) (hc : Continuous w) :
    Quiet S w 0 := by
  refine E.quiet_of_wheel p _ hs.mem PowerSeries.WithPiTopology.continuous_C
    (hs.ready_wind τ).quiet ?_ hz hc
  intro q hq
  rw [E.wheel_token (hs.outside hq) (hs.degree q hq), ← E.fare_singleton _ (hs.outside hq)]
  exact IsRegular.of_ne_zero (E.fare_ne τ _)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
