module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.StatementsRecoveryTarget
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Signal
public import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# Prime-power atoms, reindexed
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target

open Sonar

/-- Signed, centered coefficients of the log derivative. -/
def flux (T : Target) (n : ℕ) : ℝ :=
  if h : IsPrimePow n then
    let i := Nat.Primes.prodNatEquiv.symm ⟨n,h⟩
    (-Real.log i.1.val * T.t i.1 (i.2+1) / n)
  else 0

theorem flux_zero (T : Target) {n} (h : ¬ IsPrimePow n) :
    T.flux n = 0 := _root_.dite_eq_right h

theorem flux_primePow (T : Target) {p j : ℕ} (hp : p.Prime) (hj : 0 < j) :
    T.flux (p^j) = -Real.log p * T.t p j / (p^j : ℕ) := by
  cases j with
  | zero => simp at hj
  | succ k =>
    have h := hp.isPrimePow.pow hj.ne'
    have e : Nat.Primes.prodNatEquiv.symm ⟨_,h⟩ = (⟨p,hp⟩,k) :=
      Nat.Primes.prodNatEquiv.symm_apply_apply (⟨p,hp⟩,k)
    rw [flux, _root_.dite_eq_left h]
    simp only [e]

theorem flux_prime (T : Target) {p : ℕ} (hp : p.Prime) :
    T.flux p = -Real.log p * T.t p 1 / p := by simpa using T.flux_primePow hp Nat.zero_lt_one

local notation "q" => (Subtype.val : Nat.Primes → ℕ)

theorem flux_size (T : Target) (i : Nat.Primes × ℕ) :
    (T.flux (size q i) : ℂ) = atom q (fun p j => T.t p j) i := by
  rw [atom, size, T.flux_primePow i.1.prop (Nat.zero_lt_succ _)]
  push_cast
  rfl

theorem size_injective : Function.Injective (size q) :=
  Subtype.val_injective.comp Nat.Primes.prodNatEquiv.injective

theorem size_range {n : ℕ} : n ∈ Set.range (size q) ↔ IsPrimePow n := by
  constructor
  · rintro ⟨i,rfl⟩; exact (Nat.Primes.prodNatEquiv i).prop
  · intro h
    obtain ⟨i,hi⟩ := Nat.Primes.prodNatEquiv.surjective ⟨n,h⟩
    exact ⟨i, congrArg Subtype.val hi⟩

theorem hasSum_size {M : Type*} [AddCommMonoid M] [TopologicalSpace M] (g : ℕ → M)
    (h : ∀ n, ¬ IsPrimePow n → g n = 0) (a : M) :
    HasSum g a ↔ HasSum (fun i => g (size q i)) a :=
  (size_injective.hasSum_iff (fun n hn => h n (mt size_range.mpr hn))).symm

theorem finsum_size {M : Type*} [AddCommMonoid M] (g : ℕ → M)
    (h : ∀ n, ¬ IsPrimePow n → g n = 0) :
    (∑ᶠ n, g n) = ∑ᶠ i, g (size q i) := by
  rw [← finsum_mem_range size_injective]
  refine finsum_congr fun n => ?_
  by_cases hn : n ∈ Set.range (size q)
  · simp [hn]
  · simp [h n (mt size_range.mpr hn)]

theorem finsum_flux (T : Target) (F : ℕ → ℂ) :
    (∑ᶠ n, T.flux n * F n) = ∑ᶠ i, atom q (fun p j => T.t p j) i * F (size q i) := by
  rw [finsum_size]
  · simp only [flux_size]
  · intro n hn; simp [flux_zero _ hn]

theorem finsum_flux_diff (T U : Target) (F : ℕ → ℂ) :
    (∑ᶠ n, ((T.flux n : ℂ) - U.flux n) * F n) =
      ∑ᶠ i, (atom q (fun p j => T.t p j) i - atom q (fun p j => U.t p j) i) * F (size q i) := by
  rw [finsum_size]
  · simp only [flux_size]
  · intro n hn; simp [flux_zero _ hn]

theorem hasSum_flux (T : Target) (F : ℕ → ℂ) (a : ℂ) :
    HasSum (fun n => T.flux n * F n) a ↔
      HasSum (fun i => atom q (fun p j => T.t p j) i * F (size q i)) a := by
  rw [hasSum_size]
  · simp only [flux_size]
  · intro n hn; simp [flux_zero _ hn]

theorem hasSum_flux_diff (T U : Target) (F : ℕ → ℂ) (a : ℂ) :
    HasSum (fun n => ((T.flux n : ℂ) - U.flux n) * F n) a ↔
      HasSum (fun i => (atom q (fun p j => T.t p j) i - atom q (fun p j => U.t p j) i) *
        F (size q i)) a := by
  rw [hasSum_size]
  · simp only [flux_size]
  · intro n hn; simp [flux_zero _ hn]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Recovery.Target
