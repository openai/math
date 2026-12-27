module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard.Core

/-!
# Integer boxes: existence via integrality and recovery mod b
-/

set_option autoImplicit false

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard

open Abelian Trace BSD BSD.Common

open Polynomial

variable {n q : ℕ}

private theorem estimates (s : Multiset ℂ)
    (hi : ∀ z ∈ s, IsIntegral ℤ z)
    (hq : ∀ z ∈ s, ‖z‖ ≤ q) (i : ℕ) :
    let c := ((s.map fun z ↦ X - C z).prod).coeff i
    IsIntegral ℤ c ∧ ‖c‖ ≤ (1 + (q : ℝ)) ^ s.card := by
  induction s using Multiset.induction_on generalizing i with
  | empty =>
      cases i <;> simp [coeff_one, isIntegral_one, isIntegral_zero]
  | cons z s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, sub_mul,
        coeff_sub, coeff_C_mul, Multiset.card_cons, pow_succ]
      simp only [Multiset.mem_cons, forall_eq_or_imp] at hi hq
      specialize ih hi.2 hq.2
      dsimp at ih
      generalize ((s.map fun z ↦ X - C z).prod) = p at *
      have hx : IsIntegral ℤ ((X * p).coeff i) ∧
          ‖(X * p).coeff i‖ ≤ (1 + (q : ℝ)) ^ s.card := by
        cases i with
        | zero =>
            rw [coeff_X_mul_zero, norm_zero]
            exact ⟨isIntegral_zero, by positivity⟩
        | succ i => rw [coeff_X_mul]; exact ih i
      refine ⟨hx.1.sub (hi.1.mul (ih i).1), ?_⟩
      rw [mul_comm _ (_ + _), add_mul, one_mul]
      refine (norm_sub_le ..).trans (add_le_add hx.2 ?_)
      rw [norm_mul]
      exact mul_le_mul hq.1 (ih i).2 (norm_nonneg _) (Nat.cast_nonneg _)

theorem exists_box {Q : Polynomial ℂ} (hm : Q.Monic) (hd : Q.natDegree ≤ n)
    (hr : ∃ P : Polynomial ℚ, Q = P.map (algebraMap ℚ ℂ))
    (hi : ∀ z ∈ Q.roots, IsIntegral ℤ z)
    (hq : ∀ z ∈ Q.roots, ‖z‖ ≤ q) :
    ∃ P, Box n q P ∧ toC P = Q := by
  have sp := IsAlgClosed.splits Q
  have hs (i) := estimates _ hi hq i
  dsimp at hs
  rw [← sp.eq_prod_roots_of_monic hm, ← sp.natDegree_eq_card_roots] at hs
  have lift : Q ∈ Set.range toC := by
    change Q ∈ Set.range (Polynomial.map (Int.castRingHom ℂ))
    rw [← lifts_iff_set_range, lifts_iff_coeff_lifts]
    intro i
    obtain ⟨P, hp⟩ := hr
    have hh := (hs i).1
    rw [hp, coeff_map] at hh ⊢
    rw [isIntegral_algebraMap_iff (A := ℚ) (B := ℂ),
      IsIntegrallyClosed.isIntegral_iff] at hh
    obtain ⟨z, hz⟩ := hh
    exact ⟨z, by rw [← hz]; simp⟩
  obtain ⟨P, rfl⟩ := lift
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  refine ⟨P, ⟨?_, ?_, fun i ↦ ?_⟩, rfl⟩
  · apply hinj
    rw [map_one, ← leadingCoeff_map_of_injective hinj]
    exact hm
  · rwa [← natDegree_map_eq_of_injective hinj]
  · have h := (hs i).2.trans (pow_le_pow_right₀ (by simp) hd)
    rw [toC, coeff_map] at h
    rw [← Nat.cast_le (α := ℝ)]
    simpa using h

theorem box_eq {b : ℕ} (hb : 2 * (1+q)^n < b) {P Q : Polynomial ℤ}
    (hp : Box n q P) (hq : Box n q Q)
    (e : P.map (Int.castRingHom (ZMod b)) = Q.map (Int.castRingHom (ZMod b))) :
    P = Q := by
  ext i
  have ec := congrArg (fun R ↦ R.coeff i) e
  rw [coeff_map, coeff_map] at ec
  have h : (b : ℤ) ∣ P.coeff i - Q.coeff i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub]
    exact sub_eq_zero.mpr ec
  by_contra hne
  have hle : b ≤ (P.coeff i - Q.coeff i).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne))
      (by simpa using Int.natAbs_dvd_natAbs.mpr h)
  have h₁ := hp.coeff i
  have h₂ := hq.coeff i
  omega

theorem finite_box (n q : ℕ) : Finite {P // Box n q P} := by
  let B : ℤ := (((1+q)^n : ℕ) : ℤ)
  let f : {P // Box n q P} → Fin (n+1) → Set.Icc (-B) B :=
    fun P i ↦ ⟨P.1.coeff i, by have := P.2.coeff i; constructor <;> omega⟩
  refine Finite.of_injective f (fun P Q e ↦ Subtype.ext ?_)
  ext i
  rcases le_or_gt i n with h | h
  · exact congrArg Subtype.val (congrFun e ⟨i, Nat.lt_succ_of_le h⟩)
  · rw [coeff_eq_zero_of_natDegree_lt (P.2.degree.trans_lt h),
      coeff_eq_zero_of_natDegree_lt (Q.2.degree.trans_lt h)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar.Postcard
