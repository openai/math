module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gale.Condition
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.FiniteCalculation
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionScheme
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiniteFree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.AVResult
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.DimensionKernel

/-!
# The Frobenius equation for an elliptic special fiber
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gale

open GS CategoryTheory Limits
open Module (finrank)

variable {k : Type} [Field k]

variable [Finite k]

section
omit [Finite k]

variable (G : GS k) [G.IsAV]

private lemma isIsogeny (hd : G.dim = 1) (f : G ⟶ G) (hf : f ≠ 0) : f.IsIsogeny :=
  (f.finiteIsogeny_iff_surj.mpr ⟨f.surjective_one hd.le hf,le_rfl⟩).isIsogeny

/-- In dimension one, faithfulness just uses nonzero endomorphisms are isogenies. -/
lemma faithful (hd : G.dim = 1) (ℓ : Nat.Primes)
    (hl : 0 < finrank ℚ_[ℓ] (G.Vp ℓ)) :
    Function.Injective (onVpEnd (G := G) ℓ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  by_contra h
  have b := ((isIsogeny G hd f h).bijective_onVp ℓ).injective
  change Function.Injective (onVpEnd ℓ f) at b
  have := Module.nontrivial_of_finrank_pos hl
  obtain ⟨x,y,hxy⟩ := exists_pair_ne (G.Vp ℓ)
  rw [hf] at b
  exact hxy (b rfl)
end

section
variable (G : GS k) [G.IsAV]

@[expose] noncomputable def av_a : ℤ := Nat.card k + (1 : ℤ) - Nat.card (G.pts k)

open Polynomial in
lemma av_law (hd : G.dim = 1) :
    av_a G ^ 2 ≤ 4 * (Nat.card k : ℤ) ∧ Law (Nat.card k) (av_a G) G.arith := by
  obtain ⟨ℓ,_⟩ := exists_aux_prime k
  obtain ⟨d⟩ := nonempty_avWeil G
  let F := onVpEnd ℓ G.arith
  have hd' : finrank ℚ_[ℓ] (G.Vp ℓ) = 2 := by rw [finrank_Vp, hd, mul_one]
  have hr := (d.isRealization_Vp ℓ).det d.toAVDegree
  have hdF : LinearMap.det F = Nat.card k := by
    rw [hr, d.deg_arith, hd, pow_one, map_natCast]
  have quad (m n : ℤ) :
      LinearMap.det (onVpEnd ℓ ((m : End G) - (n : End G)*G.arith)) =
        (m : ℚ_[ℓ])^2 - n * LinearMap.trace _ _ F * m + (n : ℚ_[ℓ])^2 * Nat.card k := by
    have he := LinearMap.eval_charpoly ((n : ℚ_[ℓ]) • F) (m : ℚ_[ℓ])
    rw [GaleTwo.charpoly_two _ hd', eval_add, eval_sub, eval_pow, eval_mul,
        eval_X, eval_C, eval_C, map_smul, smul_eq_mul, LinearMap.det_smul,
        hdF, hd', Algebra.smul_def, map_intCast, map_intCast] at he
    rw [map_sub, map_mul, map_intCast, map_intCast]
    exact he.symm
  have htF : LinearMap.trace _ _ F = av_a G := by
    have e := quad (-1) (-1)
    rw [hr, Int.cast_neg, Int.cast_one, neg_one_mul, sub_neg_eq_add, add_comm (-1),
      ← sub_eq_add_neg, show G.arith - 1 = G.lang from rfl, d.deg_lang, map_natCast,
      Int.cast_neg, Int.cast_one] at e
    rw [av_a]
    push_cast
    rw [e]
    ring
  have pos (f : End G) : ∃ n : ℕ, LinearMap.det (onVpEnd ℓ f) = n := by
    by_cases hz : f = 0
    · have := Module.nontrivial_of_finrank_pos (lt_of_lt_of_eq (by decide) hd'.symm)
      exact ⟨0,by rw [hz, map_zero, LinearMap.det_zero'', Nat.cast_zero]⟩
    · rw [hr, d.deg_isogeny _ (isIsogeny G hd f hz), map_natCast]
      exact ⟨_,rfl⟩
  constructor
  · apply sub_nonneg.mp
    obtain ⟨n,hn⟩ := pos ((av_a G : End G) - ((2 : ℤ) : End G) * G.arith)
    rw [quad, htF, Int.cast_ofNat] at hn
    suffices h : 4 * (Nat.card k : ℤ) - av_a G ^ 2 = n by rw [h]; positivity
    apply Int.cast_injective (α := ℚ_[ℓ])
    push_cast
    rw [← hn]
    ring
  · unfold Law
    apply faithful G hd ℓ (by omega)
    rw [map_add, map_sub, map_pow, map_mul, map_intCast, map_natCast, map_zero]
    have h := ch_two hd' F
    rw [htF, hdF, Algebra.smul_def, map_intCast, ← Algebra.algebraMap_eq_smul_one, map_natCast] at h
    exact h

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Gale
