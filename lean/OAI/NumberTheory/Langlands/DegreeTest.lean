module

public import OAI.NumberTheory.Langlands.LocalFieldFinite
public import OAI.NumberTheory.Langlands.LocalFieldIntegers
public import OAI.NumberTheory.Langlands.LocalFieldDegree
import OAI.NumberTheory.Langlands.ResidueGalSurjective

/-!
# Intrinsic degree test

A direct characterization useful for documenting Weil groups and
conventions without unpacking the construction of the degree map.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open IsLocalRing Multiplicative

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- Residue-power test for degree n, arithmetic sign. -/
@[expose] def FrobTest (n : ℤ) (σ : AbsGal K) : Prop :=
  ∀ x : AlgClosure K, ‖x‖ ≤ 1 →
    if 0 ≤ n then ‖σ x - x ^ (resCard K ^ n.toNat)‖ < 1
    else ‖(σ x) ^ (resCard K ^ (-n).toNat) - x‖ < 1

namespace AbsGal

local notation "F" => finiteFrob (resField K) (resField (AlgClosure K))

private lemma degree_pair (a b : ℕ) (σ : AbsGal K) :
    (degree K σ).toAdd = (a : ZHat) - b ↔
    ∀ x : AlgClosure K, ‖x‖ ≤ 1 →
      ‖(σ x) ^ (resCard K ^ b) - x ^ (resCard K ^ a)‖ < 1 := by
  rw [eq_sub_iff_add_eq', ← ofAdd.injective.eq_iff, ofAdd_add]
  change ofAdd _ * degree K σ = ofAdd _ ↔ _
  rw [← (ZHat.frob_injective (resField K) (resField (AlgClosure K))).eq_iff,
    map_mul, ← residueGal_eq_frob, ZHat.frob_natCast, ZHat.frob_natCast]
  have key (x : integers (AlgClosure K)) :
      ((F ^ b) * residueGal K (AlgClosure K) σ) (residue _ x) =
        (F ^ a) (residue _ x) ↔
        ‖(σ x) ^ (resCard K ^ b) - x.val ^ (resCard K ^ a)‖ < 1 := by
    rw [AlgEquiv.mul_apply, residueGal_residue, finiteFrob_pow_apply, finiteFrob_pow_apply,
      ← map_pow, ← map_pow (residue _) x, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
      integers.mem_maximalIdeal]
    simp [integers.coe_gal, resCard]
  constructor
  · intro h x hx
    exact (key ⟨x,hx⟩).mp (by rw [h])
  · intro h
    ext x
    obtain ⟨x,rfl⟩ := residue_surjective x
    exact (key x).mpr (h x x.property)

lemma degree_test (n : ℤ) (σ : AbsGal K) :
    (degree K σ).toAdd = n ↔ FrobTest K n σ := by
  unfold FrobTest
  have cast (n : ℤ) (h : 0 ≤ n) : (n.toNat : ZHat) = (n : ZHat) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
  by_cases h : 0 ≤ n
  · simpa [h, cast n h] using degree_pair K n.toNat 0 σ
  · simpa [h, cast (-n) (by omega)] using degree_pair K 0 (-n).toNat σ

lemma inertia_test (σ : AbsGal K) :
    σ ∈ inertia K ↔ ∀ x : AlgClosure K, ‖x‖ ≤ 1 → ‖σ x - x‖ < 1 := by
  change (degree K σ).toAdd = 0 ↔ _
  simpa [FrobTest] using degree_test K 0 σ

end AbsGal
end OAI.NumberTheory.Langlands
