module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle.Vice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Crit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Euler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Split
import OAI.NumberTheory.BirchSwinnertonDyer.Frobenius
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.RohrlichTw

/-!
# High primitive evaluations

A detecting family with nonvanishing by Rohrlich.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle

open Common Patch Brand Filter
open Nat (Primes)
open scoped PowerSeries.WithPiTopology
open PowerSeries (X)

variable {E : EC ℚ} {p : Primes} {S : Finset Primes} {j : ℕ}

local notation "Z" => ℤ_[p]
local notation "R" => Λ p
local notation "U" => (1 + X)

@[expose] def High (E : EC ℚ) (p : Primes) (S : Finset Primes) (j : ℕ) : Prop :=
  ∀ (τ : Branch p) (f : Λ p →+* ℂ), IsPrimitiveRoot (f U) (p.val ^ j) →
    E.twS S (fun q => f (wind τ (ratPlace q).arithFrob)) ≠ 0

lemma high (E : EC ℚ) (hp : p ∈ S) :
    ∀ᶠ j in atTop, High E p S j := by
  have ht : Tendsto (rad p + ·) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_left ..) tendsto_id
  filter_upwards [eventually_gt_atTop 0,
    ht.eventually (E.rohrlich_twS p.val 1)] with j hj H τ f h
  obtain ⟨χ,prim,w⟩ := gal_primitive τ f hj h
  refine H 1 χ prim S _ (fun q hq => (w _).trans ?_)
  have ne : ¬ q.val ∣ p.val ^ (rad p + j) := by
    intro d
    have : q = p :=
      Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.prop p.prop).mp (q.prop.dvd_of_dvd_pow d))
    exact hq (this.symm ▸ hp)
  rw [cycMod_arithFrob (ratPlace q) ne]
  rw [Subsingleton.elim (q.val : ZMod 1) 1, map_one, one_mul]
  rfl

section
variable {O : Type} [CommRing O] [Algebra ℤ_[p] O] {f : Λ p →ₐ[ℤ_[p]] O}

lemma High.ne (h : High E p S j) (τ : Branch p)
    (prim : IsPrimitiveRoot (f U) (p.val ^ j)) [IsDomain O] (ψ : O →+* ℂ) :
    E.twS S (fun q => ψ (f (wind τ (ratPlace q).arithFrob))) ≠ 0 := by
  refine h τ (ψ.comp f.toRingHom) ?_
  have pos := pow_pos p.prop.pos j
  rw [← Polynomial.isRoot_cyclotomic_iff_charZero pos, ← Polynomial.map_cyclotomic _ ψ]
  exact (prim.isRoot_cyclotomic pos).map

lemma finite_wind (τ : Branch p) (hj : 0 < j)
    (prim : IsPrimitiveRoot (f U) (p.val ^ j)) : (Set.range (f ∘ wind τ)).Finite := by
  obtain ⟨χ,_,h⟩ := gal_primitive τ f.toRingHom hj prim
  exact (Set.finite_range χ).subset (by rintro _ ⟨g,rfl⟩; exact ⟨_,(h g).symm⟩)

end

theorem sample (E : EC ℚ) (hp : p ∈ S) (τ : Branch p) (i : Warp p)
    {x : R} (hx : x ≠ 0) :
    ∃ f : R →+* ℂ, EC.Test p (wind τ) i f ∧ f x ≠ 0 ∧
      E.twS S (fun q => f (wind τ (ratPlace q).arithFrob)) ≠ 0 := by
  obtain ⟨j,hj,H,K⟩ := ((eventually_gt_atTop 0).and ((high E hp).and (survives hx))).exists
  obtain ⟨O,_,_,_,_,_,_,_,_,_,f,h⟩ := exists_stone p j hj
  have : ContinuousSMul Z O := Tight.continuousSMul
  have : IsModuleTopology Z O := Tight.isModuleTopology Z O
  let := (i.base.comp (algebraMap Z _)).toAlgebra
  have inj : Function.Injective (algebraMap Z ℂ) :=
    i.base.injective.comp (FaithfulSMul.algebraMap_injective Z ℚ_[p])
  have := (faithfulSMul_iff_algebraMap_injective _ _).mpr inj
  let ψ : O →ₐ[Z] ℂ := IsAlgClosed.lift
  refine ⟨_, .mk f (Tight.continuous f.toRingHom) (finite_wind τ hj h.prim)
    ψ.toRingHom ψ.commutes, ?_, H.ne τ h.prim ψ.toRingHom⟩
  let := ψ.toRingHom.toAlgebra
  have : IsScalarTower Z O ℂ := .of_algebraMap_eq (fun a => (ψ.commutes a).symm)
  exact (map_ne_zero_iff _ (Algebra.IsAlgebraic.injective_tower_top O inj)).mpr (K h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Shuttle
