module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Plus
public import Mathlib.Topology.LocallyConstant.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LandGalois
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Separate
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.PurelyInseparable.Basic

/-!
# The action on the absolute integral closure of a normal domain
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon

variable {K R : Type} [Field K] [CommRing R] [Algebra R K]

theorem ac_lc (x : AlgebraicClosure K) :
    IsLocallyConstant (fun σ : Gal(AlgebraicClosure K/K) => σ x) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro σ
  refine ⟨_, (stabilizer_isOpen_of_isIntegral x).preimage
    (continuous_const.mul continuous_id : Continuous (fun τ => σ⁻¹ * τ)), ?_, ?_⟩
  · change (σ⁻¹ * σ) x = x
    rw [inv_mul_cancel]
    rfl
  · intro τ h
    change σ⁻¹ (τ x) = x at h
    apply σ⁻¹.injective
    simpa using h

namespace Plus

theorem lc_act (x : Plus R K) : IsLocallyConstant (fun σ => act R σ x) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro σ
  obtain ⟨U, a, b, c⟩ := (IsLocallyConstant.iff_exists_open _).mp (ac_lc x.val) σ
  exact ⟨U, a, b, fun τ h => Subtype.ext (c τ h)⟩

variable [IsFractionRing R K]

theorem pow_sep (p : ℕ) [ExpChar R p] (x : Plus R K) :
    ∃ n : ℕ, (x ^ p ^ n).val ∈ separableClosure K (AlgebraicClosure K) := by
  let S := separableClosure K (AlgebraicClosure K)
  have := expChar_of_injective_ringHom (IsFractionRing.injective R K) p
  have := expChar_of_injective_ringHom (algebraMap K S).injective p
  obtain ⟨n, y, e⟩ := IsPurelyInseparable.pow_mem S p x.val
  exact ⟨n, show x.val ^ p ^ n ∈ S from e ▸ y.property⟩

variable {D : Type} [CommRing D] [IsDomain D]

omit [IsFractionRing R K] in
theorem pow_inj [IsDomain R] (u : R →+* D) (p : ℕ) [e : ExpChar R p] (n : ℕ) :
    Function.Injective (fun x : D => x ^ p ^ n) := by
  cases e with
  | zero => simp [Function.Injective]
  | prime hp =>
      have := CharP.of_ringHom_of_ne_zero u p hp.ne_zero
      have : ExpChar D p := .prime hp
      simpa only [Function.Injective, iterateFrobenius_def] using iterateFrobenius_inj D p n

variable [IsIntegrallyClosed R]

theorem fixed_sep (x : Plus R K)
    (s : x.val ∈ separableClosure K (AlgebraicClosure K))
    (h : ∀ σ, act R σ x = x) :
    ∃ r, algebraMap R (Plus R K) r = x := by
  let S := separableClosure K (AlgebraicClosure K)
  let y : S := ⟨x.val, s⟩
  have hy (τ : Gal(S/K)) : τ y = y := by
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure K) τ
    exact Subtype.ext ((σ.restrictNormal_commutes S y).trans (congrArg Subtype.val (h σ)))
  obtain ⟨z, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr hy
  have ex : algebraMap K _ z = x.val := congrArg Subtype.val e
  have hz : IsIntegral R z :=
    (isIntegral_algebraMap_iff (A := K) (B := (AlgebraicClosure K))).mp
      (by rw [ex]; exact x.property)
  obtain ⟨r, rfl⟩ := (isIntegrallyClosed_iff K).mp ‹_› hz
  exact ⟨r, Subtype.ext ex⟩

theorem transitive (u v : Plus R K →+* D)
    (e : u.comp (algebraMap R _) = v.comp (algebraMap R _)) :
    ∃ σ, u.comp (act R σ) = v := by
  have := compact_galois K (AlgebraicClosure K)
  refine translates (act R) (act_one R) (act_mul R) lc_act u v fun x h => ?_
  have := domain R K
  obtain ⟨n, s⟩ := pow_sep (ringExpChar R) x
  obtain ⟨r, rpow⟩ := fixed_sep _ s fun σ => by rw [map_pow, h]
  apply pow_inj (u.comp (algebraMap R _)) (ringExpChar R) n
  dsimp only
  rw [← map_pow, ← map_pow, ← rpow]
  exact DFunLike.congr_fun e r

end Plus
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon
