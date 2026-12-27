module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel.Clock
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel.Lustre
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FixedField
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Complex

/-! # Common Weil coefficients -/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
open Polynomial Common P4

private def strings (s : Multiset ℂ) : Polynomial ℂ :=
  (s.map (fun x => Polynomial.X - Polynomial.C x)).prod

private lemma price {B : ℝ} (b : 0 ≤ B)
    (s : Multiset ℂ) (h : ∀ x ∈ s, IsIntegral ℤ x ∧ ‖x‖ ≤ B) (j : ℕ) :
    IsIntegral ℤ ((strings s).coeff j) ∧
      ‖(strings s).coeff j‖ ≤ (1+B)^s.card := by
  induction s using Multiset.induction_on generalizing j with
  | empty => cases j <;> simp [strings, coeff_one,isIntegral_one,isIntegral_zero]
  | cons x s ih =>
      obtain ⟨i,k⟩ := h x (by simp)
      specialize ih (fun y hy => h y (by simp [hy]))
      let Q := Polynomial.X * strings s
      have a : IsIntegral ℤ (Q.coeff j) ∧ ‖Q.coeff j‖ ≤ (1+B)^s.card := by
        cases j with
        | zero =>
            simp [Q,isIntegral_zero]; positivity
        | succ j => simpa [Q] using ih j
      unfold strings
      rw [Multiset.map_cons,Multiset.prod_cons,sub_mul,coeff_sub,coeff_C_mul,
        Multiset.card_cons,pow_succ',add_mul,one_mul]
      refine ⟨a.1.sub (i.mul (ih j).1), (norm_sub_le ..).trans (add_le_add a.2 ?_)⟩
      rw [norm_mul]
      exact mul_le_mul k (ih j).2 (norm_nonneg _) b

private lemma fixup {ℓ : Nat.Primes} (z : ℤ_[ℓ]) {x : ℂ}
    (h : IsIntegral ℤ x) (e : ∀ [Algebra ℚ_[ℓ] ℂ], watch ℓ z = x) :
    ∃ a : ℤ, (a : ℂ) = x := by
  have fixed (σ : ℂ ≃+* ℂ) : σ x = x := by
    let := padicComplex ℓ
    nth_rw 1 [← e]
    exact @e (σ.toRingHom.comp (algebraMap ℚ_[ℓ] ℂ)).toAlgebra
  obtain ⟨q,rfl⟩ := fixed_aut (K := ℚ) x fun σ _ => fixed σ
  rw [isIntegral_algebraMap_iff (A := ℚ) (B := ℂ),
    IsIntegrallyClosed.isIntegral_iff] at h
  obtain ⟨a,rfl⟩ := h
  exact ⟨a,by simp⟩

private lemma beats {R : Type} [Ring R] (z : R) (a : ℕ → ℤ) (n : ℕ) :
    hval z ((List.range n).map a) = ∑ j ∈ Finset.range n, a j • z^j := by
  induction n generalizing a with
  | zero => simp [hval]
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,hval,List.map_map,ih,
      Finset.sum_mul,Finset.sum_range_succ',pow_zero,add_comm]
    simp [pow_succ,mul_assoc]


variable {A : Coeff} {p : Nat.Primes} {n : ℕ}

public theorem common_score (l : A.IsLow) (odd : p.val ≠ 2) (good : A.GoodAt p) (h : Even n) :
    ∃ a : ℕ → ℤ,
      (∀ (ℓ : Nat.Primes), p ≠ ℓ → ∀ j,
        (A.act ℓ ((ratPlace p).arithFrob ^ n)).charpoly.coeff j = a j) ∧
      a 0 ≠ 0 ∧ (∀ j, |(a j : ℝ)| ≤ (1 + (p:ℝ)^n)^Fintype.card A.ι) ∧
      Matches A p n ((List.range (Fintype.card A.ι + 1)).map a) := by
  obtain ⟨s,b,e⟩ := lustre l odd good h
  let m (ℓ : Nat.Primes) := A.act ℓ ((ratPlace p).arithFrob ^ n)
  have w (ℓ : Nat.Primes) (ne : p ≠ ℓ) j [Algebra ℚ_[ℓ] ℂ] :
      watch ℓ ((m ℓ).charpoly.coeff j) = (strings s).coeff j := by
    rw [← coeff_map, (IsAlgClosed.splits _).eq_prod_roots_of_monic
      ((m ℓ).charpoly_monic.map _), ← e ℓ ne]
    rfl
  let q : Nat.Primes := ⟨2,Nat.prime_two⟩
  have pq : p ≠ q := fun f => odd (congrArg Subtype.val f)
  choose a ha using fun j => fixup _ (price (by positivity) s b j).1 (@w q pq j)

  have eqn (ℓ) (ne : p ≠ ℓ) (j) : (m ℓ).charpoly.coeff j = a j := by
    let := padicComplex ℓ
    have inj : Function.Injective (watch ℓ) :=
      (algebraMap ℚ_[ℓ] ℂ).injective.comp (FaithfulSMul.algebraMap_injective _ _)
    apply inj
    rw [w ℓ ne,map_intCast,ha]
  refine ⟨a,eqn,?_,?_,?_⟩
  · intro z
    have u : IsUnit (m q) := (Group.isUnit _).map (A.act q)
    have d : (m q).det ≠ 0 := (u.map Matrix.detMonoidHom).ne_zero
    apply d
    rw [Matrix.det_eq_sign_charpoly_coeff,eqn q pq,z, Int.cast_zero,mul_zero]
  · let := padicComplex q
    have card : s.card = Fintype.card A.ι := by
      rw [← e q pq, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
        Matrix.charpoly_monic _ |>.natDegree_map,Matrix.charpoly_natDegree_eq_dim]
    intro j
    simpa [← ha, card] using (price (by positivity) s b j).2
  · intro ℓ ne
    have t := (m ℓ).aeval_self_charpoly
    rw [aeval_eq_sum_range,Matrix.charpoly_natDegree_eq_dim] at t
    simp only [eqn ℓ ne, Int.cast_smul_eq_zsmul] at t
    rw [beats]
    exact t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
