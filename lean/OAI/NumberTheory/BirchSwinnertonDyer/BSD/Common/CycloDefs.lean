module

public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter

/-!
# Cyclotomic characters

Finite-level and p-adic cyclotomic characters on the absolute Galois group.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

local instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

variable (K : Type*) [Field K]

/-- The p-adic cyclotomic character (also in char p where it is trivial). -/
def cyc (p : Nat.Primes) : Gal(AlgebraicClosure K/K) →* ℤ_[p.val]ˣ :=
  (cyclotomicCharacter (AlgebraicClosure K) p).comp
    (MulSemiringAction.toRingAut _ _)

theorem cyc_continuous (p : Nat.Primes) : Continuous (cyc K p) :=
  cyclotomicCharacter.continuous _ _ _

variable [CharZero K]

/-- The mod-n cyclotomic character. -/
def cycMod (n : ℕ) [NeZero n] : Gal(AlgebraicClosure K/K) →* (ZMod n)ˣ :=
  (modularCyclotomicCharacter (AlgebraicClosure K)
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ n)).comp
      (MulSemiringAction.toRingAut _ _)

variable {K} {m n : ℕ} [NeZero m] [NeZero n]

theorem cycMod_spec (g : Gal(AlgebraicClosure K/K)) {ζ : AlgebraicClosure K}
    (h : ζ ^ n = 1) :
    g ζ = ζ ^ (cycMod K n g).val.val :=
  modularCyclotomicCharacter.spec _ (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ n)
    g.toRingEquiv (rootsOfUnity.mkOfPowEq ζ h).property

theorem cyc_toZModPow (g : Gal(AlgebraicClosure K/K)) (p : Nat.Primes) (i : ℕ) :
    PadicInt.toZModPow i (cyc K p g).val = (cycMod K (p.val ^ i) g).val :=
  cyclotomicCharacter.toZModPow p _

theorem cycMod_unique (g : Gal(AlgebraicClosure K/K)) {ζ : AlgebraicClosure K}
    (h : IsPrimitiveRoot ζ n) (a : ZMod n) :
    (cycMod K n g).val = a ↔ g ζ = ζ ^ a.val := by
  rw [cycMod_spec _ h.pow_eq_one]
  exact ⟨fun e ↦ congrArg (fun z : ZMod n ↦ ζ ^ z.val) e, fun e ↦
    ZMod.val_injective _ <| h.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) e⟩

theorem cycMod_unique_nat (g : Gal(AlgebraicClosure K/K)) {ζ : AlgebraicClosure K}
    (h : IsPrimitiveRoot ζ n) (a : ℕ) :
    (cycMod K n g).val = a ↔ g ζ = ζ ^ a := by
  rw [cycMod_unique _ h, ZMod.val_natCast, ← pow_eq_pow_mod _ h.pow_eq_one]

theorem cycMod_cast (g : Gal(AlgebraicClosure K/K)) (d : m ∣ n) :
    (cycMod K m g).val = ZMod.castHom d (ZMod m) (cycMod K n g).val := by
  obtain ⟨ζ,h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) m
  have H : ζ ^ n = 1 := by
    obtain ⟨k,hk⟩ := d
    rw [hk, pow_mul, h.pow_eq_one, one_pow]
  change _ = ZMod.cast (cycMod K n g).val
  rw [← ZMod.natCast_val]
  exact (cycMod_unique_nat g h _).mpr <| cycMod_spec g H

open IntermediateField Filter Topology in
theorem cycMod_open_ker (K : Type*) [Field K] [CharZero K] (n : ℕ) [NeZero n] :
    IsOpen ((cycMod K n).ker : Set Gal(AlgebraicClosure K/K)) := by
  obtain ⟨ζ,h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) n
  let := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K) ζ)
  refine (cycMod K n).ker.isOpen_of_mem_nhds (mem_of_superset
    (K⟮ζ⟯.fixingSubgroup_isOpen.mem_nhds K⟮ζ⟯.fixingSubgroup.one_mem) ?_)
  intro g hg
  have : g ζ = ζ := hg ⟨ζ, mem_adjoin_simple_self K ζ⟩
  change cycMod K n g = 1
  apply Units.ext
  simpa using ((cycMod_unique_nat g h 1).mpr <| by rw [pow_one, this])

variable {L : Type*} [Field L] [CharZero L]

theorem cycMod_restrict (g : Gal(AlgebraicClosure L/L)) (g' : Gal(AlgebraicClosure K/K))
    (i : AlgebraicClosure K →+* AlgebraicClosure L)
    (h : ∀ x, g (i x) = i (g' x)) :
    cycMod L n g = cycMod K n g' := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) n
  have hiζ : (i ζ)^n = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  symm
  apply Units.ext
  rw [cycMod_unique _ hζ]
  exact i.injective <| by rw [← h, map_pow, cycMod_spec _ hiζ]

theorem cyc_restrict (p : Nat.Primes)
    (g : Gal(AlgebraicClosure L/L)) (g' : Gal(AlgebraicClosure K/K))
    (i : AlgebraicClosure K →+* AlgebraicClosure L)
    (h : ∀ x, g (i x) = i (g' x)) :
    cyc L p g = cyc K p g' := by
  apply Units.ext
  refine PadicInt.ext_of_toZModPow.mp fun j ↦ ?_
  rw [cyc_toZModPow, cyc_toZModPow, cycMod_restrict g g' i h]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
