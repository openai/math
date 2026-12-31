module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Projection
public import Mathlib.LinearAlgebra.Lagrange
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.PoleData
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal.Tate

/-!
# Interpolation algebra and coefficient estimates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal

open AlgebraicGeometry.Langlands

open Filter Topology

open Polynomial

variable {p : ℕ} [Fact p.Prime]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → Cp p}

def cardPoly (v : ι → Cp p) (i : ι) := Lagrange.basis Finset.univ v i

lemma cardPoly_degree (hv : Function.Injective v) (i : ι) :
    (cardPoly v i).natDegree ≤ Fintype.card ι := by
  rw [cardPoly, Lagrange.natDegree_basis hv.injOn (Finset.mem_univ _),
    Finset.card_univ]
  exact Nat.sub_le ..

lemma cardPoly_eval (hv : Function.Injective v) (i j : ι) :
    (cardPoly v i).eval (v j) = if i = j then 1 else 0 := by
  split
  · subst j
    exact Lagrange.eval_basis_self hv.injOn (Finset.mem_univ _)
  · rename_i h
    exact Lagrange.eval_basis_of_ne h (Finset.mem_univ _)

lemma cardPoly_reconstruct (hv : Function.Injective v) {Q : (Cp p)[X]}
    (h : Q.natDegree < Fintype.card ι) (x : Cp p) :
    ∑ i, (cardPoly v i).eval x * Q.eval (v i) = Q.eval x := by
  have hd : Q.degree < (Finset.univ (α := ι)).card :=
    degree_le_natDegree.trans_lt (by simpa)
  have he := congrArg (eval x) (Lagrange.eq_interpolate hv.injOn hd)
  simpa [cardPoly,Lagrange.interpolate_apply,eval_finsetSum,mul_comm] using he.symm

lemma cardPoly_delta {n : ℕ} {v : Fin n → Cp p} (hv : Function.Injective v)
    (a b : Fin n) :
    ∑ i, (cardPoly v i).coeff a.val * v i ^ b.val = if b = a then 1 else 0 := by
  have hd : (X ^ b.val : (Cp p)[X]).degree < (Finset.univ (α := Fin n)).card := by simp
  have he := congrArg (fun P => P.coeff a.val) (Lagrange.eq_interpolate hv.injOn hd)
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul] at he
  simpa [cardPoly,coeff_X_pow,
    mul_comm,Fin.ext_iff,eq_comm] using he.symm

lemma cardPoly_mem {E : Subfield (Cp p)} (h : ∀ i, v i ∈ E) (i j) :
    (cardPoly v i).coeff j ∈ E := by
  have hp : cardPoly v i ∈ polyRing E.toSubring :=
    prod_mem fun k _ => mul_mem (ring_C (E.inv_mem (E.sub_mem (h i) (h k))))
      (sub_mem ring_X (ring_C (h k)))
  exact hp j

lemma norm_cardPoly (v : ι → Cp p) (i : ι) (x) :
    ‖(cardPoly v i).eval x‖ =
      ∏ j ∈ Finset.univ.erase i, (dist (v i) (v j))⁻¹ * dist x (v j) := by
  simp [cardPoly,Lagrange.basis,Lagrange.basisDivisor,eval_prod,norm_prod,dist_eq_norm]

lemma polyBound_of_circle {Q : (Cp p)[X]} {M : ℝ} (h : ∀ x, ‖x‖ = 1 → ‖Q.eval x‖ ≤ M) :
    PolyBound Q M := by
  obtain ⟨x,hx,hq⟩ := exists_poly_norming Q
  intro i
  rw [← TateAlg.coeffOne_ofPolynomial]
  exact (TateAlg.norm_coeffOne_le _ i).trans (hq.trans (h x hx))

lemma polyBound_of_shell {Q : (Cp p)[X]} {M s : ℝ} (hs : s < 1)
    (h : ∀ x, s ≤ ‖x‖ → ‖x‖ < 1 → ‖Q.eval x‖ ≤ M) : PolyBound Q M := by
  intro i
  by_contra! hn
  have ct : Continuous (fun r : ℝ => ‖Q.coeff i‖ * r ^ i) := by fun_prop
  have he : ∀ᶠ r in 𝓝[<] (1:ℝ), M < ‖Q.coeff i‖ * r ^ i :=
    ((ct.tendsto 1).eventually (lt_mem_nhds (by simpa))).filter_mono nhdsWithin_le_nhds
  obtain ⟨d,hd,hgt⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp he
  obtain ⟨a,-,ha,hlt⟩ := alg_shell (p := p) (max_lt hs hd)
  obtain ⟨hs',hd'⟩ := max_lt_iff.mp ha
  have bad : M < ‖Q.coeff i‖ * ‖a‖ ^ i := hgt ⟨hd',hlt⟩
  let n := max Q.natDegree i + 1
  let R := ∑ j ∈ Finset.range n, monomial j (Q.coeff j * a ^ j)
  have hr : PolyBound R M := by
    refine polyBound_of_circle (fun x hx => ?_)
    have hx' : ‖a*x‖ = ‖a‖ := by rw [norm_mul,hx,mul_one]
    have eq : R.eval x = Q.eval (a*x) := by
      unfold R
      rw [eval_finsetSum, eval_eq_sum_range' (show Q.natDegree < n by unfold n; omega)]
      simp [mul_pow,mul_assoc]
    rw [eq]
    exact h _ (by rw [hx']; exact hs'.le) (by rwa [hx'])
  exact bad.not_ge (by simpa [R,coeff_monomial,show i < n by unfold n; omega] using hr i)

lemma cardPoly_bound (hv : ∀ i, ‖v i‖ ≤ 1) {d : ℝ} (hd : 0 < d) (h1 : d ≤ 1)
    (h : ∀ i j, i ≠ j → d ≤ dist (v i) (v j)) (i : ι) :
    PolyBound (cardPoly v i) (d⁻¹ ^ Fintype.card ι) := by
  refine polyBound_of_circle (fun x hx => ?_)
  rw [norm_cardPoly]
  refine le_trans (Finset.prod_le_prod₀ (fun _ _ => by positivity)
    (g := fun _ => d⁻¹) (fun j hj => ?_)) ?_
  · rw [dist_eq_norm x]
    exact (mul_le_of_le_one_right (by positivity) (Ultra.sub hx.le (hv j))).trans
      (inv_anti₀ hd (h i j (Finset.mem_erase.mp hj).1.symm))
  · rw [Finset.prod_const]
    exact pow_le_pow_right₀ ((one_le_inv₀ hd).mpr h1) (Finset.card_le_univ _)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Literal
