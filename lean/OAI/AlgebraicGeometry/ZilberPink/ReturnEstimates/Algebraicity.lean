module

public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Standard
public import Mathlib.FieldTheory.IntermediateField.Basic

/-!
# External algebraicity by internal tests

Compare Nonstandard.poly_event. Here control degree and coefficients,
and conversely represent internal polynomials of standard degree.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard Polynomial

private theorem fromExt : ∀ᵂ M, ∀ (K : IntermediateField ℚ (★ ℂ)) (p : Polynomial K),
    ∃ q : ★(ℂ[X]), Standard ☆(q.natDegree) ∧ (∀ i : ★ ℕ, ☆(q.coeff i) ∈ K) ∧
      ∀ x : ★ ℂ, ☆(q.eval x) = aeval x p := by
  eventually M =>
  intro K p
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' =>
    obtain ⟨q,s,c,e⟩ := hp
    obtain ⟨q',s',c',e'⟩ := hp'
    refine ⟨q + q', (s.max s').of_le ?_, fun i => ?_, fun x => ?_⟩
    · transfer; exact natDegree_add_le ..
    · apply Set.mem_of_eq_of_mem _ (K.add_mem (c i) (c' i))
      transfer; exact coeff_add ..
    · rw [map_add, ← e, ← e']
      transfer; exact eval_add
  | monomial n a =>
    let z : ★ ℂ := a
    refine ⟨☆(monomial ⬡(n : ★ ℕ) z), (standard_natCast n).of_le ?_, fun i => ?_, fun x => ?_⟩
    · transfer; exact natDegree_monomial_le ..
    · apply show ∀ {x : ★ ℂ}, x = z ∨ x = 0 → x ∈ K from by
        rintro x (rfl|rfl)
        · exact a.prop
        · exact K.zero_mem
      transfer
      rw [coeff_monomial]
      split <;> simp
    · rw [aeval_monomial]
      change _ = z * x ^ n
      transfer; simp

private theorem toExt : ∀ᵂ M, ∀ (K : IntermediateField ℚ (★ ℂ))
    (n : ★ ℕ), Standard n → ∀ (q : ★(ℂ[X])), ☆(q.natDegree) ≤ n →
      (∀ i : ★ ℕ, ☆(q.coeff i) ∈ K) →
      ∃ p : Polynomial K, ∀ x : ★ ℂ, ☆(q.eval x) = aeval x p := by
  eventually M =>
  intro K n hn
  refine Standard.induction ?_ ?_ hn
  · intro q hd c
    refine ⟨C ⟨_, c 0⟩, fun x => ?_⟩
    rw [aeval_C, IntermediateField.algebraMap_apply]
    transfer [hd]
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)]
    simp
  · intro n _ ih q hd c
    obtain ⟨p,e⟩ := ih ☆(q.divX) (by
        transfer [hd]
        rw [natDegree_divX_eq_natDegree_tsub_one]
        omega)
      (fun i => Set.mem_of_eq_of_mem (by transfer; exact coeff_divX) (c (i+1)))
    refine ⟨p * X + C ⟨_, c 0⟩, fun x => ?_⟩
    rw [map_add, map_mul, ← e, aeval_X, aeval_C, IntermediateField.algebraMap_apply]
    transfer
    simpa using congrArg (eval x) (divX_mul_X_add q).symm

theorem algebraic_test : ∀ᵂ M, ∀ (K : IntermediateField ℚ (★ ℂ)) (x : ★ ℂ),
    IsAlgebraic K x ↔
    ∃ q : ★(ℂ[X]), ☆(q ≠ 0 ∧ q.IsRoot x) ∧ Standard ☆(q.natDegree) ∧
      ∀ i : ★ ℕ, ☆(q.coeff i) ∈ K := by
  eventually M =>
  intro K x
  constructor
  · rintro ⟨p,hp,hx⟩
    obtain ⟨q,s,c,e⟩ := ‡fromExt K p
    obtain ⟨y,hy'⟩ : ∃ y : ★ ℂ, aeval y p ≠ 0 := by
      by_contra! h
      apply Polynomial.map_ne_zero (f := algebraMap K (★ ℂ)) hp
      exact Polynomial.funext (fun y => by rw [eval_map_algebraMap, h, eval_zero])
    rw [← e] at hy' hx
    refine ⟨q, ?_, s, c⟩
    transfer [hy',hx]
    exact ⟨fun h => hy' (by simp [h]), hx⟩
  · rintro ⟨q,hx,s,c⟩
    obtain ⟨p,e⟩ := ‡toExt K _ s q le_rfl c
    refine ⟨p, ?_, by rw [← e]; transfer [hx]; exact hx.2⟩
    intro hp
    rw [hp] at e
    simp only [map_zero] at e
    transfer [hx,e]
    exact hx.1 (Polynomial.funext fun y => by simpa using e y)

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
