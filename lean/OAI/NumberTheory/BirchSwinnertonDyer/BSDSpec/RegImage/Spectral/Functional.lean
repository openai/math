module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.PolyRep.Lambda
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The spectral trick

An auxiliary polynomial identity to force a simple operator annihilator
on each element of a vector space. We'll construct polynomials by
applying primitive-evaluation to a determinant.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage

namespace Spectral

open Polynomial

variable {K : Type} [AddCommGroup K] [Module ℚ K]
  (ψ : K →ₗ[ℚ] K)

/-- Vector-valued polynomial of degree ≤ r, no constant coefficient,
linear coefficient x, satisfying the functional equation. Specified by
pairing with any linear functional; no compatibility needed. -/
def Law (r : ℕ) (x : K) : Prop :=
  ∃ P : (K →ₗ[ℚ] ℚ) → ℚ[X], ∀ l,
    (P l).natDegree ≤ r ∧
    (P l).coeff 0 = 0 ∧ (P l).coeff 1 = l x ∧
    (P (l ∘ₗ ψ)).comp (-(X^2)) =
      (1 + X)^r * (P l).comp (-X) + (1 - X)^r * P l

def op (r : ℕ) : K →ₗ[ℚ] K := ψ - ((2 : ℚ)^r) • LinearMap.id

variable {ψ}

private theorem poly_ne : (X + 1 : ℚ[X]) ≠ 0 := by
  intro h
  simpa using congrArg (eval 0) h

/-- Divide out the would-be top weight. -/
theorem step {r : ℕ} {x : K} (h : Law ψ (r+1) x) : Law ψ r (op ψ (r+1) x) := by
  obtain ⟨P, h⟩ := h
  let a : ℚ := 2^(r+1)
  have hdiv (l) : X + 1 ∣ P (l ∘ₗ ψ) - C a * P l := by
    rw [show (X + 1 : ℚ[X]) = X - C (-1) by simp,
      dvd_iff_isRoot, IsRoot, eval_sub, eval_mul, eval_C, sub_eq_zero]
    have e := congrArg (eval (-1)) (h l).2.2.2
    norm_num [eval_comp] at e
    exact e
  choose Q hQ using hdiv
  refine ⟨Q, fun l => ?_⟩
  have hz : (Q l).coeff 0 = 0 := by
    have e := congrArg (fun p => (p : ℚ[X]).coeff 0) (hQ l)
    simpa [(h _).2.1] using e.symm
  refine ⟨?_, hz, ?_, ?_⟩
  · by_cases hq : Q l = 0
    · simp [hq]
    have hle : ((X+1)*Q l).natDegree ≤ r+1 := by
      rw [← hQ]
      exact (natDegree_sub_le _ _).trans <| max_le (h _).1 ((natDegree_C_mul_le _ _).trans (h _).1)
    rw [natDegree_mul poly_ne hq, show (X + 1 : ℚ[X]).natDegree = 1 from
      by simp] at hle
    omega
  · have e := congrArg (fun p => (p : ℚ[X]).coeff 1) (hQ l)
    simpa only [add_mul, coeff_add, coeff_sub, one_mul,
      coeff_X_mul, coeff_C_mul, (h _).2.2.1, hz, zero_add, op, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_sub, map_smul, smul_eq_mul] using e.symm
  · have f :
        ((X+1)*Q (l ∘ₗ ψ)).comp (-(X^2)) =
          (1+X)^(r+1) * ((X+1)*Q l).comp (-X) + (1-X)^(r+1) * ((X+1)*Q l) := by
      rw [← hQ, ← hQ]
      simp only [sub_comp, mul_comp, C_comp, (h _).2.2.2]
      ring
    have ne : (-X^2 + 1 : ℚ[X]) ≠ 0 := by
      intro h'
      simpa using congrArg (eval 0) h'
    simp only [mul_comp, add_comp, X_comp, one_comp, pow_succ _ r] at f
    apply mul_left_cancel₀ ne
    rw [f]; ring

private theorem absorbs {i j : ℕ} (ne : i ≠ j) {S : Submodule ℚ K}
    (h : LinearMap.ker (op ψ i) ≤ S) :
    LinearMap.ker (op ψ i) ≤ S.map (op ψ j) := by
  intro x hx
  have e : ψ x = (2:ℚ)^i • x := sub_eq_zero.mp hx
  have hne : (2:ℚ)^i - 2^j ≠ 0 :=
    sub_ne_zero.mpr ((pow_right_strictMono₀ (show (1:ℚ) < 2 by decide)).injective.ne ne)
  refine ⟨((2:ℚ)^i - 2^j)⁻¹ • x, S.smul_mem _ (h hx), ?_⟩
  rw [map_smul]
  change _ • (ψ x - (2:ℚ)^j • x) = x
  rw [e, ← sub_smul, inv_smul_smul₀ hne]

/-- Thus x is spanned by eigenvectors with eigenvalues
2 to the j, 1 ≤ j ≤ r. -/
theorem Law.mem {r : ℕ} {x : K} (h : Law ψ r x)
    {S : Submodule ℚ K} (hs : ∀ j, 0 < j → j ≤ r → LinearMap.ker (op ψ j) ≤ S) :
    x ∈ S := by
  induction r generalizing x S with
  | zero =>
    have : x = 0 := by
      obtain ⟨P, h⟩ := h
      apply (Module.forall_dual_apply_eq_zero_iff ℚ x).mp
      intro l
      rw [← (h l).2.2.1]
      exact coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (h l).1)
    rw [this]
    exact S.zero_mem
  | succ r ih =>
    have hu : op ψ (r+1) x ∈ S.map (op ψ (r+1)) :=
      ih (step h) (fun j hj le => absorbs (by omega) (hs j hj (by omega)))
    obtain ⟨y, hy, e⟩ := hu
    have : x - y ∈ LinearMap.ker (op ψ (r+1)) :=
      LinearMap.mem_ker.mpr (by rw [map_sub, e, sub_self])
    simpa using S.add_mem (hs _ (Nat.succ_pos _) le_rfl this) hy

theorem Law.project {r : ℕ} {x : K} (h : Law ψ r x) (m : ℕ) :
    x ∈ LinearMap.ker (op ψ m) ⊔ LinearMap.range (op ψ m) := by
  apply h.mem
  intro j _ _
  obtain rfl | ne := eq_or_ne j m
  · exact le_sup_left
  · exact le_sup_of_le_right ((absorbs ne le_top).trans (by rw [LinearMap.range_eq_map]))

open PolyRep

variable {n : ℕ} (E : Fun n →ₗ[ℚ] K)
  (hleib : ∀ {m k} (ρ : PolyRep n m) (σ : PolyRep n k),
    E (ρ.char * σ.char) = (m : ℚ) • E σ.char + (k : ℚ) • E ρ.char)

private theorem one_side (a : ℚ) (y : Fun n)
    (h : ∀ {m} (ρ : PolyRep n m),
      E (ρ.char * y) = (m : ℚ) • E y + (y 1) • E ρ.char) :
    E (value n a * y) = (value n a 1) • E y + (y 1) • E (value n a) := by
  simp only [value_sum, coeff_lambda, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul,
    h, Finset.sum_apply, Pi.smul_apply, char_one,
    Finset.sum_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [smul_add, smul_assoc, smul_comm (y 1)]

include hleib

private theorem both (a b : ℚ) :
    E (value n a * value n b) =
      ((1+a)^n) • E (value n b) + ((1+b)^n) • E (value n a) := by
  rw [← value_at_one, ← value_at_one n b]
  refine one_side E a _ (fun ρ => ?_)
  rw [mul_comm, add_comm, one_side E b _ (fun σ => by rw [hleib, char_one]), char_one]

theorem e_one : E 1 = 0 := by
  have h : (PolyRep.const n 1).char = 1 := by
    rw [char_const, Nat.cast_one]
    rfl
  have he := hleib (PolyRep.const n 1) (PolyRep.const n 1)
  simpa [h, eq_comm] using he

/-- The standard-representation value of such a tangent vector
satisfies the functional equation. -/
theorem tangent
    (hψ : ∀ {m} (ρ : PolyRep n m), ψ (E ρ.char) = E (PolyRep.sq n ρ.char)) :
    Law ψ n (E (std n).char) := by
  let P (l : K →ₗ[ℚ] ℚ) : ℚ[X] :=
    ∑ i ∈ Finset.range (n+1), C (l (E (PolyRep.coeff n i))) * X ^ i
  have hc (l i) : (P l).coeff i = l (E (PolyRep.coeff n i)) := by
    simp only [P, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    split
    · rfl
    · rw [coeff_high (by omega), map_zero, map_zero]
  have hev (l a) : (P l).eval a = l (E (value n a)) := by
    simp only [P, value_sum, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C,
      map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hp (a) : ψ (E (value n a)) = E (PolyRep.sq n (value n a)) := by
    simp only [value_sum, coeff_lambda, map_sum, map_smul, hψ]
  refine ⟨P, fun l => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
      rw [hc, coeff_high hi, map_zero, map_zero]
  · rw [hc, PolyRep.coeff_zero, e_one E hleib, map_zero]
  · rw [hc, PolyRep.coeff_one]
  · refine Polynomial.funext fun a => ?_
    simp only [eval_add, eval_mul, eval_comp, eval_neg, eval_pow, eval_one, eval_X,
      hev, LinearMap.comp_apply, hp, sq_value, both E hleib, map_add, map_smul, smul_eq_mul,
      sub_eq_add_neg]

end Spectral
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage
