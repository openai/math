module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.Ghost
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Descend the rational function -/

@[expose] public section
noncomputable section
open PowerSeries

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.PolyFrac

variable {K E : Type*} [Field K] [Field E]

lemma descend_series (L : PolyFrac E) (i : K →+* E) (F : K⟦X⟧)
    (h : F.map i = L.series) :
    ∃ M : PolyFrac K, M.series = F := by
  let := i.toAlgebra
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero' E)
  have create (P : Polynomial E) : ∃ Q : Polynomial K,
      ∀ n, Q.coeff n = f (P.coeff n) := by
    induction P using Polynomial.induction_on' with
    | add P P' h h' =>
      exact ⟨h.choose + h'.choose, fun n => by
        rw [Polynomial.coeff_add, Polynomial.coeff_add, map_add, h.choose_spec, h'.choose_spec]⟩
    | monomial n x =>
      exact ⟨Polynomial.monomial n (f x), fun j => by
        rw [Polynomial.coeff_monomial, Polynomial.coeff_monomial]
        split <;> simp⟩
  obtain ⟨P,hP⟩ := create L.num
  obtain ⟨Q,hQ⟩ := create L.den
  let M : PolyFrac K := ⟨P,Q,
    by rw [← Polynomial.coeff_zero_eq_eval_zero,hP,Polynomial.coeff_zero_eq_eval_zero,L.num0,hf],
    by rw [← Polynomial.coeff_zero_eq_eval_zero,hQ,Polynomial.coeff_zero_eq_eval_zero,L.den0,hf]⟩
  refine ⟨M, Eq.symm ((M.eq_series _).mpr ?_)⟩
  change F * Q = (P : K⟦X⟧)
  ext n
  rw [Polynomial.coeff_coe,hP,← Polynomial.coeff_coe, ← L.series_den, ← h, coeff_mul,
    coeff_mul,map_sum]
  apply Finset.sum_congr rfl
  intro ij _
  rw [Polynomial.coeff_coe,hQ,coeff_map,Polynomial.coeff_coe]
  exact (map_smul f _ _).symm

lemma descend [CharZero E] (L : PolyFrac E) (i : K →+* E)
    (h : ∀ n, 0 < n → L.ghost n ∈ Set.range i) :
    ∃ M : PolyFrac K, (M.map i).Cross L := by
  have hcoeff (n : ℕ) : coeff n L.series ∈ i.fieldRange := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => simp
      | succ n =>
        rw [← mul_div_cancel_right₀ (coeff _ _) (show (n+1 : E) ≠ 0 by
          exact_mod_cast Nat.succ_ne_zero n), L.ghost_recurrence]
        apply div_mem _ (add_mem (natCast_mem _ _) (one_mem _))
        apply sum_mem
        intro ij hj
        rw [Finset.mem_antidiagonal] at hj
        exact mul_mem (h _ (Nat.succ_pos _)) (ih _ (by omega))
  change ∀ n, ∃ c, i c = coeff n L.series at hcoeff
  choose c hc using hcoeff
  have he : (PowerSeries.mk c).map i = L.series := by ext; simp [hc]
  obtain ⟨M,hM⟩ := L.descend_series i _ he
  exact ⟨M,by rw [cross_iff,series_map,hM,he]⟩

end OAI.AlgebraicGeometry.FunctionFieldBSD.PolyFrac
