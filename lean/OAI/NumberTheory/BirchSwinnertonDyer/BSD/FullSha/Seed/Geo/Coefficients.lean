module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Geometry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.HouseAPI

/-!
# Clearing coefficients on finite polynomial families
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2 Filter


namespace Seed

open MvPolynomial

namespace Geo

variable {ι ι' : Type}

lemma small_of_integral (p : Poly ι)
    (h : ∀ m, IsIntegral ℤ (p.coeff m)) : ∃ H, Small H p := by
  choose f hf using fun m => House.exists_of_integral (h m)
  obtain ⟨H,hH⟩ := (p.support.finite_toSet.image f).bddAbove
  refine ⟨H,fun m => ?_⟩
  by_cases hm : p.coeff m = 0
  · rw [hm]; exact House.zero
  · exact (hf m).mono (hH ⟨m,mem_support_iff.mpr hm,rfl⟩)


lemma clear_finite {s : Set Qbar} (hs : s.Finite) :
    ∃ a : ℤ, a ≠ 0 ∧ ∀ x ∈ s, IsIntegral ℤ ((a : Qbar) * x) := by
  have : Algebra.IsAlgebraic ℤ Qbar :=
    ⟨fun x => (IsFractionRing.isAlgebraic_iff ℤ ℚ _).mpr (Algebra.IsAlgebraic.isAlgebraic x)⟩
  obtain ⟨a,h,h'⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ hs.toFinset
  simpa [zsmul_eq_mul] using (show ∃ a : ℤ, a ≠ 0 ∧ ∀ x ∈ hs.toFinset, IsIntegral ℤ (a • x) from ⟨a,h,h'⟩)

abbrev push {K : Level} : MvPolynomial ι K →+* Poly ι :=
  map (algebraMap K Qbar)

abbrev scale {K : Level} (a : ℤ) (p : MvPolynomial ι K) : Poly ι :=
  (a : Qbar) • push p

variable {K : Level}

lemma scale_based (a : ℤ) (p : MvPolynomial ι K) :
    Based K.toIntermediateField (scale a p) := by
  intro m
  unfold scale push
  rw [coeff_smul, coeff_map,smul_eq_mul]
  exact mul_mem (intCast_mem _ _) (p.coeff m).property


lemma scale_hom (a : ℤ) {p : MvPolynomial ι K} {d} (h : p.IsHomogeneous d) :
    (scale a p).IsHomogeneous d :=
  (homogeneousSubmodule _ _ d).smul_mem (a : Qbar) (show (push p).IsHomogeneous d from h.map _)

lemma scale_eval (a : ℤ) (p : MvPolynomial ι K) (v : ι → Qbar) :
    (scale a p).eval v = (a : Qbar) * eval₂ (algebraMap K Qbar) v p := by
  rw [scale, smul_eq_C_mul,map_mul,eval_C,push, eval_map]

lemma clear_scale (s : Set (MvPolynomial ι K)) (hs : s.Finite) :
    ∃ a : ℤ, (a : Qbar) ≠ 0 ∧ ∀ p ∈ s, ∃ H, Small H (scale a p) := by
  obtain ⟨a,h,hi⟩ := clear_finite
    (hs.biUnion fun p _ => ((push p).support.finite_toSet.image ((push p).coeff)))
  refine ⟨a,by exact_mod_cast h,fun p hp => small_of_integral _ fun m => ?_⟩
  rw [scale, coeff_smul]
  by_cases hm : (push p).coeff m = 0
  · rw [hm,smul_zero]; exact isIntegral_zero
  · exact hi _ (Set.mem_iUnion₂.mpr ⟨p,hp,m,mem_support_iff.mpr hm,rfl⟩)


abbrev ev (x : ι → Qbar) : MvPolynomial ι K →+* Qbar := eval₂Hom (algebraMap K Qbar) x

lemma homogen (i : ι) (p : MvPolynomial ι K) :
    ∀ᶠ d in atTop, ∃ P : MvPolynomial ι K, P.IsHomogeneous d ∧
      ∀ v, ev v P = v i ^ d * ev ((v i)⁻¹ • v) p := by
  induction p using induction_on with
  | C a =>
    exact Eventually.of_forall fun d =>
      ⟨_, isHomogeneous_C_mul_X_pow a i d, fun v => by simp [ev,mul_comm]⟩
  | add p q hp hq =>
    refine (hp.and hq).mono ?_
    rintro d ⟨⟨P,h,e⟩,⟨Q,k,r⟩⟩
    exact ⟨_,h.add k,fun v => by rw [map_add,map_add,e,r,mul_add]⟩
  | mul_X p j hp =>
    obtain ⟨d,h⟩ := eventually_atTop.mp hp
    filter_upwards [eventually_ge_atTop (d+2)]
    rintro (_|n) hn
    · omega
    obtain ⟨P,k,e⟩ := h n (by omega)
    refine ⟨_,k.mul (isHomogeneous_X _ j), fun v => ?_⟩
    rw [map_mul,e,map_mul,pow_succ]
    simp only [ev,eval₂Hom_X',Pi.smul_apply,smul_eq_mul]
    by_cases h : v i = 0
    · rw [h, zero_pow (by omega)]; simp
    · field_simp

end Geo
end Seed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
